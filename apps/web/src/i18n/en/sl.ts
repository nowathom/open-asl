import type { Translation } from '..';

/** What a Squad Leader game words differently: its own terms and rule numbers, and nothing of rules it does not have. */
export const slMessages: Translation = {
  'game.describe.modeFinal': 'Defensive Fire',
  'panels.stackInspector.finalFire': 'Defensive Fire',
  'board.stackPeek.finalFire': 'Defensive Fire',
  'superSpectator.checks.modeFinal': 'Defensive Fire',
  'game.describe.noLosTextDr':
    '{kind} on {hex} from {from}: {why} — {units} fired for nothing (DR {dr}, for breakdown only)',
  'game.describe.routNoInterdictionNotOpen': 'not in open ground',
  'game.describe.routNoInterdictionNoEnemy': 'out of every enemy squad\'s view or range',
  'game.fireSelection.leaderFinal': 'A leader who directed Defensive Fire cannot use a SW',

  'hud.hud.chartsTitle': 'Charts: Infantry Fire and Close Combat tables (C)',

  'panels.shortcuts.markers':
    'Hold to take the markers off the counters (broken, fire…) and read the counters underneath',
  'panels.shortcuts.select': 'Select your stack, or pick a target or destination hex',
  'panels.shortcuts.charts': 'Charts: Infantry Fire and Close Combat tables',

  'panels.closeCombat.kill': 'final DR ≤ {kill} eliminates',
  'panels.closeCombat.killNotes': '{notes}: final DR ≤ {kill} eliminates',

  'screen.composer.howToFire':
    'Right-click your stack (or press and hold on it) and choose {fire}, directed by a leader if you like. Untick units in the stack card first to fire with only some of them.',
  'screen.moveComposer.start':
    'Right-click a stack and choose {move}. Tick units in the stack card to move only some of them. Then click the green hexes.',
  'screen.moveComposer.menu': 'Right-click the stack to {end} or recover a SW.',
  'screen.moveComposer.menuLeave':
    'Right-click the stack to {end}, leave some units behind (tick them first) or recover a SW.',
  'screen.sw.destroyHint':
    'Destroy a SW so the enemy cannot use it: free, in any phase of your own player turn (SL 17.8)',

  'screen.rout.noShelter':
    'No safe way leads to woods or a building this Rout Phase (SL 13.4).',
  'screen.routComposer.hint':
    'Units marked {must} have to go (red on the map). Click a broken unit and then an amber hex to walk it one hex at a time, or right-click its hex. It takes the shortest way in MF to the nearest woods or building, never nearer to an enemy it sees nor into open ground an enemy squad covers; with no such way it is eliminated (SL 13.4). Point at a hex to see why it is barred.',
  'screen.routComposer.notReachedEnds':
    'It has not reached the cover it is making for ({ends}, marked ROUT END): click an amber hex to rout on.',
  'screen.routComposer.notReached':
    'It has not reached the cover it is making for (marked ROUT END): click an amber hex to rout on.',
  'screen.routComposer.staysNoDm': 'stays',

  'screen.setupRules.stacking': 'Stacking: 3 squads, 4 units and 10 PP per hex (SL 6.1)',
};
