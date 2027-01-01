import type { ScenarioDef, ScenarioForce } from '@asl/rules';
import { A_GE_FORCES, A_GERMAN_BUILDINGS, A_RU_FORCES, A_RUSSIAN_STONE_BUILDINGS } from './classic/asl-classic-a';

/**
 * Groups of ASL Scenario A, the later conversion of this scenario, as the 1977 card has them: two LMGs in F5 and three in
 * I7 (A has one and two), and an 8-0 in N4 (A has a 9-0 Commissar). The rest of the order of battle is the same.
 */
const CARD_UNITS: Record<string, ScenarioForce['units']> = {
  'a-ge-f5': [{ def: 'ge.467', count: 2, withSw: ['ge.LMG'] }, { def: 'ge.467', count: 1 }, { def: 'ge.L91', count: 1 }],
  'a-ge-i7': [{ def: 'ge.467', count: 3, withSw: ['ge.LMG'] }, { def: 'ge.L92', count: 1 }],
  'a-ru-n4': [{ def: 'ru.447', count: 4 }, { def: 'ru.L80', count: 1 }],
};
const fromA = (forces: ScenarioForce[]): ScenarioForce[] =>
  forces.map((f) => ({ ...f, id: f.id!.replace(/^a-/, 'sl1-'), ...(CARD_UNITS[f.id!] ? { units: CARD_UNITS[f.id!]! } : {}) }));

/**
 * Squad Leader Scenario 1, The Guards Counterattack (Stalingrad, 6 October 1942), on board 1 hexrows A-P. Order of battle,
 * set-up buildings and victory conditions checked against the 1977 card as set up in the VSQL module's scenario file.
 */
export const SQUAD_LEADER_1: ScenarioDef = {
  id: 'sl-1',
  ruleset: 'squad-leader',
  product: 'squad-leader',
  // The Squad Leader rules are in development: played on the emulators only.
  devOnly: true,
  number: '1',
  title: 'The Guards Counterattack',
  place: 'Stalingrad, Russia',
  date: '6 October 1942',
  service: { theatre: 'eastern-front', battle: 'stalingrad' },
  victoryText:
    'The Russians win at game end if they completely occupy at least two more of the stone buildings the Germans started in than they lose of their own stone buildings to complete German occupation, or if they have at least three times as many unbroken squads as the Germans. The Germans win otherwise.',
  notes: ['(Only hexrows A-P are playable)'],
  boards: [{ board: '1', position: '0,0', columns: ['A', 'P'] }],
  turns: 5,
  halfFinalTurn: false,
  month: 10,
  firstSide: 'ru',
  sides: [
    // Required by the scenario format; the Squad Leader rules never read an ELR.
    { side: 'ge', name: 'German', nationality: 'ge', elr: 5, setupFirst: true },
    { side: 'ru', name: 'Russian', nationality: 'ru', elr: 5 },
  ],
  forces: fromA([...A_GE_FORCES, ...A_RU_FORCES]),
  victory: [
    {
      kind: 'any',
      side: 'ru',
      of: [
        { kind: 'controlSwing', side: 'ru', taken: A_GERMAN_BUILDINGS, held: A_RUSSIAN_STONE_BUILDINGS, margin: 2, takenLabel: 'stone buildings first held by the Germans', heldLabel: 'stone buildings first held by the Russians' },
        { kind: 'squadRatio', side: 'ru', ratio: 3, measure: 'squads' },
      ],
    },
  ],
  ssr: [],
};

export const SQUAD_LEADER_SCENARIOS: ScenarioDef[] = [SQUAD_LEADER_1];
