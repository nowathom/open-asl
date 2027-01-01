# Squad Leader (Game Set I): what is in, and what is not

The `squad-leader` ruleset is the SK1 modules with `packages/rules/src/sl` over them. Rule numbers cited "SL" are the
classic Squad Leader rulebook's (fourth edition numbering). It is in development: open on the emulators only. It covers
what scenario 1, The Guards Counterattack (`sl-1`), needs.

| Rules | State |
| --- | --- |
| 4 Sequence of play | In: the eight phases, no fire during movement |
| 5 Movement | In: no Double Time, Assault Movement or Smoke grenades; 1/2 MF along a road (5.52); a leader carries one LMG (5.71); 4 PP carried bars a weapon from Advancing Fire (5.74) |
| 6 Stacking | In for movement, advance and rout: three squads, four units, 10 PP (6.1), exceeded only in passing (6.3). Not in: the check at set-up of the four units and 10 PP (scenario 1's groups cannot exceed them), and the excess weapons after Close Combat (6.2) |
| 8-10 Fire | In, on the 1977 Infantry Fire Table: one fire per Player Turn, no ROF, cowering or Assault Fire, full FP for units that did not move |
| 12, 13.6 Morale | In: no pin, ELR or Casualty Reduction; a leader who fails makes his stack check again |
| 13 Rout | In: the shortest way in MF to the nearest woods or building (13.4), eliminated without one; weapons are abandoned (13.5). Not in: voluntary breaking (13.7), a broken leader lending a squad his MF |
| 14 Rally | In: an unbroken leader is needed, no cover or self-rally modifier, DM comes off every Rally Phase, a 12 eliminates (18.3) |
| 16 Defensive Fire | In: movers fired at in the hexes they crossed, -2 in the open |
| 17 Machine guns | In: penetration (17.5-17.7; the FP is the one the gun has against its target), two LMGs beside the squad's own FP (17.1), weapons destroyed at no cost (17.8; not in the Rally, Rout and Close Combat Phases) |
| 18 Fate | In: berserk Russians (18.4, 18.5), breakdown, repair on a 1 (18.2) |
| 20 Close Combat | In, on the 1977 table. Not in: a leader attacking with a LMG of his own |
| 22-27 and Game Sets II-IV | Not in |

Where a line of fire runs along hexsides the firer may choose which side of it penetrating fire follows (17.7). The engine
chooses for him: the side with the most enemy units, then the fewest friends.

Values: the two tables (`packages/content/src/slTables.ts`), the machine guns (`SL_MGS` in `counters.ts`) and the card of
scenario 1 were read from the VSQL module for VASSAL and its scenario archive, as values. The module has no American LMG,
so `am.LMG` keeps its Starter Kit values. The counters are drawn by the app from the values in play
(`apps/web/src/game/slCounterArt.ts`), and `apps/web/src/i18n/en/sl.ts` holds the messages worded for this game.
