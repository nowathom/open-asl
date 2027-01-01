import type { CounterDef } from '@asl/rules';

/*
 * The counters of a Squad Leader game, drawn here from the values in play: our own drawings, not copies of the printed
 * counters. The shared art prints the Starter Kit's values and markings (ROF, Smoke exponents, classes), which Squad
 * Leader does not have.
 */

const SIZE = 192;
const INK = '#141414';
const STOCK: Record<string, string> = { ge: '#9dbad3', ru: '#c79a58', am: '#a3b573' };
const PLAIN_STOCK = '#d8d2bd';

const text = (x: number, y: number, size: number, s: string, extra = '') =>
  `<text x="${x}" y="${y}" font-family="Arial,Helvetica,sans-serif" font-weight="bold" font-size="${size}" text-anchor="middle" fill="${INK}" ${extra}>${s}</text>`;

/** A rifleman in silhouette, 60 wide and 100 high, his feet at the bottom of the box. */
const soldier = (x: number, y: number, k = 1) =>
  `<g transform="translate(${x} ${y}) scale(${k})" fill="${INK}"><path d="M19 15a12 11 0 0 1 24 0l3 3H17z"/><circle cx="31" cy="20" r="7"/><path d="M21 29h20l5 30-8 3 3 36H31l-2-28-7 28H11l9-42z"/><path d="M12 50 54 30l2 4-42 21z"/><path d="M52 24h4v12h-4z"/></g>`;
/** An officer: a peaked cap, one arm pointing the way. */
const officer = (x: number, y: number, k = 1) =>
  `<g transform="translate(${x} ${y}) scale(${k})" fill="${INK}"><path d="M20 8h22l-3 7H21zM17 15h24v3H17z"/><circle cx="31" cy="20" r="7"/><path d="M21 29h20l4 32-7 2 3 35H31l-2-28-6 28H12l8-40z"/><path d="M38 30 62 20l2 5-22 15z"/></g>`;
/** A man down, for the broken side. */
const prone = (x: number, y: number) =>
  `<g transform="translate(${x} ${y})" fill="${INK}"><path d="M4 22a12 11 0 0 1 23-4l-2 6z"/><circle cx="21" cy="26" r="7"/><path d="M26 24l44 2 40 10v8l-44-2-36-6-16 8-4-6z"/></g>`;
const machineGun = (heavy: boolean) =>
  `<g fill="${INK}"><path d="M34 84h${heavy ? 74 : 62}v${heavy ? 15 : 9}H34z"/><path d="M${heavy ? 104 : 94} 87h58v5h-58z"/><path d="M36 92l-16 16 6 6 20-16z"/><path d="M${heavy ? '74 98 48 128h7l24-26 24 26h7L84 98z' : '122 91l-10 30h5l9-24 9 24h5l-10-30z'}"/><path d="M62 72h16v12H62z"/></g>`;

const moraleBox = (morale: number) => `<path d="M62 118h68v56H62z" fill="none" stroke="${INK}" stroke-width="5"/>${text(96, 164, 50, String(morale))}`;
const modifier = (n: number) => (n > 0 ? `+${n}` : n === 0 ? '-0' : String(n));

function face(d: CounterDef, back: boolean): string | null {
  if (d.kind === 'squad') return back ? prone(40, 50) + moraleBox(d.brokenMorale) : soldier(14, 22) + soldier(64, 12, 1.05) + soldier(118, 22) + text(96, 176, 50, `${d.fp}-${d.range}-${d.morale}`);
  // The leader's own name is written up his right-hand edge (`leaderNamePlacement`).
  if (d.kind === 'leader') return back ? prone(28, 50) + moraleBox(d.brokenMorale) : officer(48, 10, 1.2) + text(84, 176, 52, `${d.morale}${modifier(d.leadership)}`);
  if (d.kind === 'sw' && (d.type === 'LMG' || d.type === 'MMG' || d.type === 'HMG')) {
    const gun = text(70, 48, 40, d.type) + machineGun(d.type !== 'LMG');
    if (back) return `${gun}<path d="M24 62 168 132M168 62 24 132" stroke="#9c1f17" stroke-width="9"/>${text(96, 176, 36, `REPAIR ${d.repair ?? 1}`)}`;
    return gun + text(152, 42, 24, d.b ? `B${d.b}` : '') + text(160, 72, 20, `${d.pp} PP`) + text(96, 176, 50, `${d.fp}-${d.range}`);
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
