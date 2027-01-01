import { useLayoutEffect } from 'react';
import { slCounters } from '@asl/content';
import type { ScenarioDef } from '@asl/rules';
import { overlayMessages } from '../i18n';
import { slMessages } from '../i18n/en/sl';
import { showSlCounters } from './assets';

let shown: ScenarioDef | null = null;
const open: { scenario: ScenarioDef }[] = [];

function show(scenario: ScenarioDef | null) {
  const next = scenario?.ruleset === 'squad-leader' ? scenario : null;
  if (next === shown) return;
  shown = next;
  showSlCounters(next && slCounters(next));
  overlayMessages(next && slMessages);
}

/**
 * The look and wording of the game `scenario` belongs to, while the calling screen is open: Squad Leader has counters and
 * terms of its own. Set during the render, so that the screen's first one already draws them.
 */
export function useEdition(scenario: ScenarioDef) {
  show(scenario);
  useLayoutEffect(() => {
    // A briefing opens over its game: closing it gives the look back to the screen beneath.
    const screen = { scenario };
    open.push(screen);
    show(scenario);
    return () => {
      open.splice(open.indexOf(screen), 1);
      show(open.at(-1)?.scenario ?? null);
    };
  }, [scenario]);
}
