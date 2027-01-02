import TypeScriptFragment

namespace OpenASL.Source

private def frontend : TypeScript.Extractor :=
  {adapter := "lean/Refinement/TypeScript/extract.mjs"}

elab "typescript% " file:str binding:str : term =>
  frontend.term file.getString binding.getString

elab "typescriptHooks% " file:str "[" names:str,* "]" : term =>
  frontend.terms file.getString (names.getElems.map ("hook:" ++ ·.getString))

elab "typescriptBindings% " file:str "[" names:str,* "]" : term =>
  frontend.bindings file.getString (names.getElems.map (·.getString))

elab "typescriptDependencies% " file:str caller:str "[" names:str,* "]" : term =>
  frontend.dependencies file.getString caller.getString (names.getElems.map (·.getString))

end OpenASL.Source
