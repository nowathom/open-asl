import Refinement.TypeScript.Deployment
import Refinement.TypeScript.QuietGame

namespace OpenASL.Contest
open Play SL1 CloseCombat

def mover : CounterId := ⟨47⟩
def f5 : Hex := ⟨5,3⟩

def move : Play.Movement.Step := ⟨[mover],⟨6,1⟩,⟨5,2⟩,[]⟩
def enter : Play.Movement.Step := ⟨[mover],move.destination,f5,[]⟩

def position : Stacking.Position := fun id =>
  if id == mover then some f5 else Setup.position Deployment.placements id

def field : Field := {
  roster := Card.roster .squadLeaderFourth
  position
  condition := fun _ => .good
  face := Card.data.face
  model := Card.data.model
  ready := fun id => Card.data.weapon id == some .ready }

def soviet : Attack := {site := f5,side := .first,attackers := [mover],targets := [⟨3⟩]}

def german (id : Nat) : Attack := {
  site := f5, side := .second, attackers := [⟨id⟩], targets := [mover],
  mounts := if id == 1 || id == 2 then [⟨⟨id + 3⟩,⟨id⟩⟩] else [] }

def duel : List Attack := [soviet,german 3]

set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option Elab.async false

theorem must_fight : ¬Planned field [] := by decide +kernel

theorem reciprocal : Planned field duel := by decide +kernel

end OpenASL.Contest
