import type { ScenarioDef } from '@asl/rules';

/**
 * Original demo scenario (not an Avalon Hill scenario) on board y for the Squad Leader rules: Infantry, leaders and machine
 * guns only. The Americans cross open ground to the stone buildings round yP5, so the defender's fire at movers in the
 * hexes they crossed (SL 16) decides the game.
 */
export const DEMO_SQUAD_LEADER_SCENARIO: ScenarioDef = {
  id: 'demo-squad-leader',
  ruleset: 'squad-leader',
  product: 'demo',
  // The Squad Leader rules are in development: played on the emulators only.
  devOnly: true,
  number: 'SL Demo 1',
  title: 'Squad Leader Demo (test scenario)',
  boards: [{ board: 'y', position: '0,0' }],
  turns: 6,
  halfFinalTurn: false,
  place: 'Training ground, Normandy',
  month: 7,
  firstSide: 'am',
  sides: [
    { side: 'am', name: 'American', nationality: 'am', elr: 5 },
    { side: 'ge', name: 'German', nationality: 'ge', elr: 5, setupFirst: true },
  ],
  forces: [
    { side: 'ge', units: [{ def: 'ge.467', count: 1, withSw: ['ge.LMG'] }], setup: { kind: 'hexes', hexes: ['yP5'] } },
    { side: 'ge', units: [{ def: 'ge.467', count: 1, withSw: ['ge.MMG'] }], setup: { kind: 'hexes', hexes: ['yP6'] } },
    { side: 'ge', units: [{ def: 'ge.447', count: 1 }], setup: { kind: 'hexes', hexes: ['yP1'] } },
    { side: 'ge', units: [{ def: 'ge.L81', count: 1 }], setup: { kind: 'hexes', hexes: ['yP5'] } },
    { side: 'am', units: [{ def: 'am.666', count: 2, withSw: ['am.LMG'] }], setup: { kind: 'hexes', hexes: ['yK8', 'yL9'] } },
    { side: 'am', units: [{ def: 'am.666', count: 2 }], setup: { kind: 'hexes', hexes: ['yJ8', 'yM9'] } },
    { side: 'am', units: [{ def: 'am.667', count: 1, withSw: ['am.MMG'] }], setup: { kind: 'hexes', hexes: ['yM9'] } },
    { side: 'am', units: [{ def: 'am.L91', count: 1 }], setup: { kind: 'hexes', hexes: ['yK8'] } },
  ],
  victory: [{ kind: 'controlHexes', side: 'am', hexes: ['yP5', 'yP6'], atLeast: 2 }],
  ssr: [],
};
