/** Proportions of the counter face, shared by DOM portraits and the Pixi board. */
import { slCountersShown } from './assets';

export function leaderNamePlacement(back: boolean, name: string) {
  // Keep the rotated name above the prone figure and morale box on the broken face.
  const room = back ? 0.46 : 0.88;
  const widthEm = name.length * 0.55; // Approximate average advance in bold Arial.
  const fontSize = Math.min(back ? 0.15 : 0.16, room / widthEm);
  // Squad Leader's own faces leave the right-hand edge free above the values.
  if (slCountersShown()) return { x: 0.9, y: back ? 0.3 : 0.38, fontSize: Math.min(0.15, (back ? 0.5 : 0.66) / widthEm) };
  return { x: back ? 0.86 : 0.61, y: back ? 0.26 : 0.48, fontSize };
}
