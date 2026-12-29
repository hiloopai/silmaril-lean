module

public import Silmaril.Machine.HDD.Thms
import Init.Omega
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Term

/-! # Small, explicit routing automation

`@[hdd_fact]` marks a routing theorem as an input to `hdd_route`. The attribute is
environment-scoped, so facts declared in independently imported modules are available
without importing a generated implementation module. `hdd_route using fact` applies one
named fact and closes its arithmetic side conditions with `omega`.

The registry form `hdd_route` uses the imported environment entries. It accepts a fact only
when its conclusion can be applied to the current goal and all resulting side conditions are
solved by `omega`. A goal with several imported facts is reported as ambiguous. This
deliberately handles routing equations only. Byte decoding, whole-file reduction and opaque
computational checks remain explicit.
-/

open Lean Elab Tactic

meta initialize hddFactAttribute : Lean.TagAttribute ← Lean.registerTagAttribute `hdd_fact "a kernel-checked HDD routing theorem consumable by `hdd_route`"

syntax (name := hddRoute) "hdd_route" (" using " ident)? : tactic
syntax (name := hddSlice) "hdd_slice" " using " "[" Lean.Parser.Tactic.rwRule,* "]" : tactic
macro_rules
  | `(tactic| hdd_slice using [$facts,*]) =>
      `(tactic| rw [$facts,*] <;> first | assumption | omega)

private meta def hddFacts (env : Environment) : List Name :=
  let state := hddFactAttribute.ext.toEnvExtension.getState env
  state.importedEntries.flatten.toList ++ state.state.toArray.toList

public meta section

private def hddApply (fact : TSyntax `ident) : TacticM Unit := do
  let rule : TSyntax ``Lean.Parser.Tactic.rwRule := ⟨fact.raw⟩
  let rwTac ← `(tactic| rw [$rule] <;> first | assumption | omega)
  evalTactic rwTac

private def hddApplyNamed (fact : TSyntax `ident) : TacticM Unit := do
  let name ← resolveGlobalConstNoOverload fact
  unless (hddFacts (← getEnv)).contains name do
    throwErrorAt fact "hdd_route: `{name}` is not an imported `@[hdd_fact]` theorem"
  hddApply fact

elab_rules : tactic
  | `(tactic| hdd_route using $fact:ident) =>
      hddApplyNamed fact
  | `(tactic| hdd_route) => do
      let facts := hddFacts (← getEnv)
      if facts.isEmpty then
        throwError "hdd_route: no registered HDD facts are imported"
      if facts.length != 1 then
        throwError "hdd_route: ambiguous registry, use `hdd_route using NAME`"
      hddApply ⟨mkIdent facts.head!⟩

end

