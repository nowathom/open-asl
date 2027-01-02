import Refinement.TypeScript.Tables

namespace OpenASL.Tables
open TypeScript Play

def lookupEnv : Option Value := do
  return .object [("statics",.object [("tables",← tables),("scenario",.object [])])]

def selectors :=
  typescriptBindings% "packages/rules/src/common/pieces.ts" ["statics"] ++
  typescriptBindings% "packages/rules/src/sk1/fire.ts" ["iftColumn"] ++
  typescriptBindings% "packages/rules/src/sk1/closeCombat.ts" ["ratio","ccOdds"]

def select (fn : String) (args : List Value) : Option Value := do
  let m := machine closed 54
  let scope ← m.bindings [] selectors
  m.apply (← scope.lookup fn) ((← lookupEnv) :: args)

def choose (n d : Nat) := select "iftColumn" [.ratio n d]

def odds (attack defense : Nat) := select "ccOdds" [.num attack,.num defense]

def asNumber : Option Value → Option Int
  | some (.num n) => some n
  | _ => none

def asText : Option Value → Option String
  | some (.str text) => some text
  | _ => none

end OpenASL.Tables
