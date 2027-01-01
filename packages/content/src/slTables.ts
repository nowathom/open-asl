import type { IftResult, Tables } from '@asl/rules';
import { SK1_TABLES } from './tables';

/*
 * The 1977 Squad Leader charts (rule numbers SL 10.3 and 20.3), values only, read from the charts of the VSQL module
 * for VASSAL.
 */

const IFT_COLUMNS = [1, 2, 4, 6, 8, 12, 16, 20, 24, 30, 36];
/** Infantry Fire Table (SL 10.3) by final dice roll from 2: `K` eliminates the hex, a number is that MC, `M` a normal MC. */
const IFT_ROWS = [
  '1 K K K K K K K K K K',
  '1 1 2 K K K K K K K K',
  'M 1 1 2 2 3 K K K K K',
  '- M 1 1 2 2 3 4 K K K',
  '- - M 1 1 2 2 3 4 K K',
  '- - - M 1 1 2 2 3 4 K',
  '- - - - M 1 1 2 2 3 4',
  '- - - - - M 1 1 2 2 3',
  '- - - - - - M 1 1 2 2',
  '- - - - - - - M 1 1 2',
  '- - - - - - - - M 1 1',
  '- - - - - - - - - M 1',
  '- - - - - - - - - - M',
].map((r) => r.split(' '));

function ift(column: number, finalDr: number): IftResult {
  if (finalDr < 2) return { kind: 'KIA' };
  const cell = IFT_ROWS[finalDr - 2]?.[IFT_COLUMNS.indexOf(column)] ?? '-';
  if (cell === 'K') return { kind: 'KIA' };
  if (cell === 'M') return { kind: 'NMC' };
  return cell === '-' ? { kind: 'none' } : { kind: 'MC', n: Number(cell) };
}

/** Close Combat Table (SL 20.3): the Kill Number, which or less eliminates; the first column is 1-5 or worse. */
const CC_KILL: [string, number][] = [
  ['<1:4', 2],
  ['1:4', 3],
  ['1:2', 4],
  ['1:1', 5],
  ['3:2', 6],
  ['2:1', 7],
  ['3:1', 8],
  ['4:1', 9],
  ['6:1', 10],
  ['8:1', 11],
];
const ccKill = (odds: string) => CC_KILL.find(([c]) => c === odds)?.[1] ?? 0;

export const SL_TABLES: Tables = {
  ...SK1_TABLES,
  iftColumns: IFT_COLUMNS,
  ift,
  ccOddsColumns: CC_KILL.map(([c]) => c),
  ccKill,
  ccKillHth: ccKill,
};
