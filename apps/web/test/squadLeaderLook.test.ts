import { afterEach, describe, expect, it } from 'vitest';
import { COUNTERS, slCounters, SQUAD_LEADER_1 } from '@asl/content';
import { counterImage, showSlCounters } from '../src/game/assets';
import { overlayMessages, t } from '../src/i18n';
import { en } from '../src/i18n/en';
import { slMessages } from '../src/i18n/en/sl';
import { counterNotes } from '../src/game/counterNotes';

const ASL_TERMS = /SK ?[1-4]|ASLRB|ROF|Interdiction|Final Fire|Smoke|Double Time|Assault|Casualty Reduction|\bCX\b|half-squad/;

afterEach(() => {
  showSlCounters(null);
  overlayMessages(null);
});

describe('the look of a Squad Leader game', () => {
  it('draws its own counters with the values in play, and only while it is shown', () => {
    const shared = counterImage('ge.LMG', false);
    showSlCounters(slCounters(SQUAD_LEADER_1));
    const face = (id: string, back = false) => decodeURIComponent(counterImage(id, back)!);
    expect(face('ge.LMG')).toContain('>2-8<');
    expect(face('ge.467')).toContain('>4-6-7<');
    expect(face('ru.L102')).toContain('>10-2<');
    expect(face('ge.LMG', true)).toMatch(/>REPAIR<.*>1</);
    showSlCounters(null);
    expect(counterImage('ge.LMG', false)).toBe(shared);
  });

  it('describes its counters without the Starter Kit markings', () => {
    const counters = slCounters(SQUAD_LEADER_1);
    showSlCounters(counters);
    for (const id of ['ge.467', 'ru.628', 'ge.LMG', 'ru.MMG', 'ge.L92']) expect(counterNotes(counters[id]!).join(' · ')).not.toMatch(/ELR|ROF|Smoke|Assault|reduces|First Line|Elite/);
    expect(counterNotes(COUNTERS['ge.467']!).join()).not.toBe('');
  });

  it('words its messages in its own terms, and leaves out other rulebooks\' numbers', () => {
    expect(t('screen.sw.destroyHint')).toContain('SK1');
    overlayMessages(slMessages);
    expect(t('game.describe.modeFinal')).toBe('Defensive Fire');
    expect(t('screen.ccComposer.declare', { rule: 'SK1 3.8' })).not.toMatch(/SK1|\(\)/);
    for (const [key, text] of Object.entries(slMessages)) {
      expect(String(text), key).not.toMatch(ASL_TERMS);
      // Every value an overlay message names is one the English call fills.
      const names = (m: unknown) => [...String(m).matchAll(/\{(\w+)\}/g)].map((x) => x[1]!);
      const given = names((en as Record<string, unknown>)[key]);
      for (const n of names(text)) expect(given, key).toContain(n);
    }
  });
});
