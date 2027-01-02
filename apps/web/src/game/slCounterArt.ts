import type { CounterDef } from '@asl/rules';
import { AMERICAN_LEADER, AMERICAN_SQUAD, BROKEN_LEADER, BROKEN_SQUAD, GERMAN_LEADER, GERMAN_SQUAD, GUARDS_SQUAD, MACHINE_GUNS, RUSSIAN_LEADER, RUSSIAN_SQUAD } from './slSilhouettes';

/*
 * The counters of a Squad Leader game, drawn here from the values in play. The pictures are traced from VASL's
 * silhouettes (`slSilhouettes.ts`). The shared art prints the Starter Kit's values and markings (ROF, Smoke exponents, classes), which Squad
 * Leader does not have.
 */

const SIZE = 192;
const INK = '#141414';
const STOCK: Record<string, string> = { ge: '#9dbad3', ru: '#c79a58', am: '#a3b573' };
const PLAIN_STOCK = '#d8d2bd';

const text = (x: number, y: number, size: number, s: string, extra = '') =>
  `<text x="${x}" y="${y}" font-family="Arial,Helvetica,sans-serif" font-weight="bold" font-size="${size}" text-anchor="middle" fill="${INK}" ${extra}>${s}</text>`;

/** A silhouette placed with the corner of its counter-sized box at x, y. */
const figure = (path: string, x = 0, y = 0, k = 1) => `<path transform="translate(${x} ${y}) scale(${(k * SIZE) / 100})" fill="${INK}" d="${path}"/>`;
const SQUADS: Record<string, string> = { ge: GERMAN_SQUAD, ru: RUSSIAN_SQUAD, am: AMERICAN_SQUAD };
const LEADERS: Record<string, string> = { ge: GERMAN_LEADER, ru: RUSSIAN_LEADER, am: AMERICAN_LEADER };
const squadFigure = (d: CounterDef) => (d.id === 'ru.628' ? GUARDS_SQUAD : SQUADS[d.nationality] ?? GERMAN_SQUAD);
const moraleBox = (morale: number) => `<path d="M118 122h62v56h-62z" fill="none" stroke="${INK}" stroke-width="5"/>${morale > 9 ? text(149, 166, 44, String(morale)) : text(149, 168, 50, String(morale))}`;
const modifier = (n: number) => (n > 0 ? `+${n}` : n === 0 ? '-0' : String(n));

function face(d: CounterDef, back: boolean): string | null {
  if (d.kind === 'squad') return back ? figure(BROKEN_SQUAD, 2, -6, 0.92) + moraleBox(d.brokenMorale) : figure(squadFigure(d), 0, -2, 1.02) + text(96, 176, 50, `${d.fp}-${d.range}-${d.morale}`);
  // The leader's own name is written up his right-hand edge (`leaderNamePlacement`).
  if (d.kind === 'leader') return back ? figure(BROKEN_LEADER) + moraleBox(d.brokenMorale) : figure(LEADERS[d.nationality] ?? GERMAN_LEADER, 42, -4, 0.76) + text(84, 180, 52, `${d.morale}${modifier(d.leadership)}`);
  if (d.kind === 'sw' && (d.type === 'LMG' || d.type === 'MMG' || d.type === 'HMG')) {
    const gun = figure((MACHINE_GUNS[d.nationality] ?? MACHINE_GUNS['ge']!)[d.type], 0, 18, 0.84) + text(136, 44, 42, d.type);
    if (back) return `${gun}<path d="M12 34 74 168M74 34 12 168" stroke="#9c1f17" stroke-width="9"/>${text(134, 120, 27, 'REPAIR')}${text(134, 172, 50, String(d.repair ?? 1))}`;
    return gun + text(136, 82, 27, d.b ? `B${d.b}` : '') + text(136, 114, 27, `${d.pp} PP`) + text(134, 172, 44, `${d.fp}-${d.range}`);
  }
  return null;
}

/** The marker of a unit that used its fire in the Defensive Fire Phase, which the shared art calls Final Fire. */
const DEFENSIVE_FIRE = `data:image/svg+xml;charset=utf-8,${encodeURIComponent(
  `<svg xmlns="http://www.w3.org/2000/svg" width="${SIZE}" height="${SIZE}" viewBox="0 0 ${SIZE} ${SIZE}"><rect x="2" y="2" width="188" height="188" rx="10" fill="#fff" stroke="#00000055" stroke-width="3"/><g fill="#c800c8" font-family="Arial,Helvetica,sans-serif" font-weight="bold" text-anchor="middle"><text x="96" y="62" font-size="33">DEFENSIVE</text><text x="96" y="122" font-size="58">FIRE</text><text x="96" y="168" font-size="34">DFPh</text></g></svg>`,
)}`;
export const slMarkerFace = (name: string): string | null => (name === 'Final' ? DEFENSIVE_FIRE : null);

const drawn = new Map<string, string | null>();

/** The face of one of `counters` as an image URL, or null for a kind of counter not drawn here. */
export function slCounterFace(d: CounterDef, back: boolean): string | null {
  const key = `${JSON.stringify(d)}${back}`;
  let url = drawn.get(key);
  if (url === undefined) {
    const art = face(d, back);
    const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${SIZE}" height="${SIZE}" viewBox="0 0 ${SIZE} ${SIZE}"><rect x="2" y="2" width="188" height="188" rx="10" fill="${STOCK[d.nationality] ?? PLAIN_STOCK}" stroke="#00000055" stroke-width="3"/>${art}</svg>`;
    url = art && `data:image/svg+xml;charset=utf-8,${encodeURIComponent(svg)}`;
    drawn.set(key, url);
  }
  return url;
}
