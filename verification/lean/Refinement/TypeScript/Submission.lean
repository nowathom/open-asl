import Refinement.TypeScript.Source

namespace OpenASL.Submission
open TypeScript

def submit := typescript% "packages/engine/src/core/engine.ts" "method:Engine:submit"

abbrev Method := Scope → Scope → Option Value
abbrev Automatic := Value → String → Option Value

def ruleError (message : String) : Value :=
  .object [("name",.str "RuleError"),("code",.str "illegal"),("message",.str message)]

private def methods (check step : Method) (auto : Automatic) : Host
  | "validate", [.object state,.object command] => check state command
  | "step", [.object state,.object command] => step state command
  | "autoResolve", [t,.str reason] => auto t reason
  | "new RuleError", [.str message] => some (ruleError message)
  | _, _ => none

def run (check step : Method) (auto : Automatic) (state command : Scope) : Option Completion := do
  let engine := Value.object [("validate",.external "validate"),("step",.external "step"),
    ("autoResolve",.external "autoResolve")]
  let machine := machine (methods check step auto) 32
  let fn ← machine.eval [("this",engine),("RuleError",.external "RuleError")] submit
  call machine.eval machine.exec fn [.object state, .object command]

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {check : Method} {state command : Scope}

theorem refused (step : Method) (auto : Automatic) {message : String}
    (error : check state command = some (.str message)) (nonempty : message.isEmpty = false) :
    run check step auto state command = some (.error (ruleError message)) := by
  ts_rw error
  ts_rw nonempty
  rfl

theorem approved (step : Method) (auto : Automatic)
    (yes : check state command = some .null) :
    run check step auto state command =
      ((step state command).bind (auto · "auto")).map Except.ok := by
  ts_rw yes
  cases h : step state command with
  | none => ts_rw h; rfl
  | some t =>
    ts_rw h
    change _ = (auto t "auto").map Except.ok
    cases a : auto t "auto" <;> ts_rw a <;> rfl

end OpenASL.Submission
