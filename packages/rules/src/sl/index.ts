import type { RuleModule } from '@asl/engine';
import { slBerserkModule } from './berserk';
import { slCloseCombatModule } from './closeCombat';
import { slDefensiveFireModule } from './defensiveFire';
import { slFireModule } from './fire';
import { slMoraleModule } from './morale';
import { slMovementModule } from './movement';
import { slPenetrationModule } from './penetration';
import { slRallyModule } from './rally';
import { slRoutModule } from './rout';

export { SL_BERSERK, chargeSteps } from './berserk';
export { penetrated } from './penetration';
export { slReturned, slTrack, type SlReturnAction } from './defensiveFire';

/** Classic Squad Leader (Avalon Hill, 1977), Game Set I, installed over the SK1 modules. Rule numbers cited "SL" are that rulebook's. */
export const slCoreModules: RuleModule[] = [slMovementModule, slMoraleModule, slFireModule, slPenetrationModule, slBerserkModule, slDefensiveFireModule, slRallyModule, slRoutModule, slCloseCombatModule];
