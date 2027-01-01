import { slReturned, type SlReturnAction } from '@asl/rules';
import type { Action, QueryEnv } from '@asl/engine';
import { t } from '../i18n';

interface Props {
  env: QueryEnv;
  legal: Omit<Action, 'side' | 'decisionId'>[];
  hexName(hex: string): string;
  run(action: Omit<Action, 'side' | 'decisionId'>): void;
}

/** Squad Leader's Defensive Fire (SL 16): put movers back in a hex they crossed to fire at them there, or send them back. */
export function SlReturnPanel({ env, legal, hexName, run }: Props) {
  const back = slReturned(env);
  const choices = legal.filter((a) => a.type === 'sl.return') as Pick<SlReturnAction, 'type' | 'target' | 'units'>[];
  if (!back && choices.length === 0) return null;
  return (
    <div className="sl-return" role="group" aria-label={t('panels.slReturn.title')}>
      <b>{back ? t('panels.slReturn.fireAt', { hex: hexName(back.target) }) : t('panels.slReturn.title')}</b>
      <div className="sl-return-choices">
        {back ? (
          <button className="ghost" onClick={() => run({ type: 'sl.restore' })}>{t('panels.slReturn.cancel')}</button>
        ) : (
          choices.map((a) => (
            <button key={a.target} className="ghost" title={t('panels.slReturn.hint')} onClick={() => run(a)}>
              {t('panels.slReturn.choice', { hex: hexName(a.target), count: a.units.length })}
            </button>
          ))
        )}
      </div>
    </div>
  );
}
