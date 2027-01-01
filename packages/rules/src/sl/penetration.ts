import { cubeLine, type Ctx, type HexId, type PieceId, type QueryEnv, type RuleModule, type SideId } from '@asl/engine';
import { byId, hexOf, otherSide, statics, unitsAt } from '../common/pieces';
import { hexOfLoc, locOf } from '../common/location';
import { FP, attackFp, iftColumn, weaponFp, weaponRange, type ApplyResultFn, type FireAttackCtx, type FirePart, type FireResolvedFn } from '../sk1/fire';
import { hasLos } from '../sk1/known';
import { drmNotes, pieceOf, sw } from '../sk1/status';
import { terrainOf } from '../sk1/terrain';

const MG_TYPES: ReadonlySet<string> = new Set(['LMG', 'MMG', 'HMG']);
const levelOf = (env: QueryEnv, hex: HexId) => statics(env).map.hex(hex)?.elevation ?? 0;
/** Buildings and woods stop penetration (SL 2.8). */
const stops = (env: QueryEnv, hex: HexId) => !!terrainOf(env, hex).routShelter;

const hexByCube = new WeakMap<object, Map<string, HexId>>();
function hexAt(env: QueryEnv, q: number, r: number): HexId | undefined {
  const map = statics(env).map;
  let m = hexByCube.get(map);
  if (!m) hexByCube.set(map, (m = new Map([...map.hexes()].map((h) => [`${h.cube.q},${h.cube.r}`, h.id]))));
  return m.get(`${q},${r}`);
}

/**
 * The hexes on the LOS from `from` through `to`, carried on to `reach` hexes, in order. Where it runs along hexsides the
 * firer chooses one side of it for the whole line (SL 17.7): both are returned.
 */
function lines(env: QueryEnv, from: HexId, to: HexId, reach: number): HexId[][] {
  const map = statics(env).map;
  const a = map.hex(from)!.cube;
  const b = map.hex(to)!.cube;
  const k = Math.ceil(reach / map.distance(from, to));
  const far = { q: a.q + (b.q - a.q) * k, r: a.r + (b.r - a.r) * k, s: a.s + (b.s - a.s) * k };
  const { hexes, alt } = cubeLine(a, far);
  const side = (pick: (i: number) => { q: number; r: number }) => {
    const out: HexId[] = [];
    for (let i = 1; i <= Math.min(reach, hexes.length - 1); i++) {
      const id = hexAt(env, pick(i).q, pick(i).r);
      if (id) out.push(id);
    }
    return out;
  };
  return [side((i) => hexes[i]!), ...(alt.some(Boolean) ? [side((i) => alt[i] ?? hexes[i]!)] : [])];
}

/** The further hexes one line of fire attacks beside its target, nearest first: those before it, then those beyond (SL 17.5, 17.6). */
function furtherHexes(env: QueryEnv, line: HexId[], from: HexId, target: HexId, side: SideId): HexId[] {
  const at = line.indexOf(target);
  if (at < 0) return [];
  const enemy = otherSide(env.state, side);
  // A hex short of the target holding only the firer's own units is fired through without effect (SL 17.6).
  const before = line.slice(0, at).filter((h) => !stops(env, h) && unitsAt(env, h, enemy).length > 0 && hasLos(env, from, h));
  const beyond: HexId[] = [];
  if (!stops(env, target))
    for (const [i, h] of line.slice(at + 1).entries()) {
      // Walls stop it too (the official answer to SL 17.5).
      if (statics(env).map.hexside?.(line[at + i]!, h)?.some((x) => x.kind === 'wall')) break;
      if (unitsAt(env, h).length > 0 && hasLos(env, from, h)) beyond.push(h);
      if (stops(env, h)) break;
    }
  return [...before, ...beyond];
}

/** The further hexes each firing MG of an attack penetrates to, with the MGs that reach them. */
export function penetrated(env: QueryEnv, attack: FireAttackCtx): Map<HexId, FirePart[]> {
  const out = new Map<HexId, FirePart[]>();
  const target = hexOfLoc(attack.target);
  const byHex = new Map<HexId, FirePart[]>();
  for (const p of attack.parts) {
    if (p.kind !== 'sw' || !MG_TYPES.has(sw(env, pieceOf(env, p.piece))?.type ?? '') || p.hex === target || !hasLos(env, p.hex, target)) continue;
    // Fire between levels does not penetrate (SL 2.8).
    if (levelOf(env, p.hex) !== levelOf(env, target)) continue;
    byHex.set(p.hex, [...(byHex.get(p.hex) ?? []), p]);
  }
  for (const [from, mgs] of [...byHex].sort(([a], [b]) => (a < b ? -1 : 1))) {
    const reach = Math.max(...mgs.map((p) => 2 * weaponRange(env, p.piece)));
    const enemies = (hexes: HexId[]) => hexes.reduce((n, h) => n + unitsAt(env, h, otherSide(env.state, attack.side)).length, 0);
    const friends = (hexes: HexId[]) => hexes.reduce((n, h) => n + unitsAt(env, h, attack.side).length, 0);
    const [hexes] = lines(env, from, target, reach)
      .map((l) => furtherHexes(env, l, from, target, attack.side))
      .sort((x, y) => enemies(y) - enemies(x) || friends(x) - friends(y));
    for (const mg of mgs) {
      // The printed firepower is the penetration factor, the target hex the first it is spent on (SL 2.8).
      const near = hexes!.filter((h) => statics(env).map.distance(from, h) <= 2 * weaponRange(env, mg.piece)).slice(0, weaponFp(env, mg.piece) - 1);
      for (const h of near) out.set(h, [...(out.get(h) ?? []), mg]);
    }
  }
  return out;
}

/** The same dice roll and firepower against each further hex, under that hex's own modifiers (SL 17.5, 17.6). */
function penetrate(ctx: Ctx, attack: FireAttackCtx, dr: number, dice: [number, number]) {
  for (const [hex, mgs] of penetrated(ctx, attack)) {
    const ids = new Set<PieceId>(mgs.map((p) => p.piece));
    const fp = attackFp(ctx, { ...attack, parts: attack.parts.filter((p) => ids.has(p.piece)) });
    const column = iftColumn(ctx, fp);
    const targets = unitsAt(ctx, hex).sort(byId).map((p) => p.id);
    if (column === null || !targets.length) continue;
    const { moving: _moving, targetHindrance: _smoke, ...rest } = attack;
    void _moving, _smoke;
    const further: FireAttackCtx = { ...rest, target: hex, targets, parts: mgs, hindrance: 0 };
    const drm = ctx.explain('fire.drm', { attack: further }, 0);
    ctx.emit('sk1.fire.attack', {
      attack: { mode: attack.mode, target: hex, parts: [...ids].sort(), ...(attack.directors?.length ? { directors: attack.directors } : {}) },
      from: [...new Set(mgs.map((p) => locOf(ctx.state, pieceOf(ctx, p.firer)) ?? hexOf(ctx.state, pieceOf(ctx, p.firer))!))].sort(),
      fp,
      column,
      dr: dice,
      drm: drm.value,
      cowered: false,
      penetration: true,
      explain: drmNotes(drm),
    });
    ctx.proc<ApplyResultFn>(FP.applyResult)(ctx, further, column, dr + drm.value, {});
  }
}

/** Machine gun penetration: one dice roll against every occupied hex along the line of fire. */
export const slPenetrationModule: RuleModule = {
  id: 'sl.penetration',
  ref: 'SL 2.8, 17.5-17.7',
  summary: 'Machine guns fire through their target at the hexes before and beyond it.',
  requires: ['sk1.fire', 'sl.fire'],
  install(r) {
    r.procedure<FireResolvedFn>(FP.fireResolved, (next) => (ctx, info) => {
      next!(ctx, info);
      if (info.dr) penetrate(ctx, info.attack, info.dr[0] + info.dr[1], info.dr);
    });
  },
};
