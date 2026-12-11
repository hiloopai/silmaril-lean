module

public import NativeFields
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Branches.HOL4
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Check both sides of each prover equation before applying the model theorems -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core NativeFields
open scoped Shallow

set_option maxRecDepth 16384
variable {D : TypeModel}

def isabelleProfile := target == .isabelle

namespace Options

theorem nativeEquations :
    optionEquations.mapM (Branch.read? (table isabelleProfile) isabelleProfile) =
      some (equations isabelleProfile) := by lem_rfl

theorem nativeSpec (e : X D ≃ Option Bool) :
    ∃ bs, optionEquations.mapM (Branch.read? (table isabelleProfile) isabelleProfile) = some bs ∧
      Branch.Specifies (table isabelleProfile) (model e) initial bs :=
  ⟨_, nativeEquations, specifies e isabelleProfile⟩

-- The identity under the binder must come from the right theory.
private theorem wrongTheory :
    (optionEquations.head?.bind fun (xs, ys) =>
      Branch.read? (table isabelleProfile) isabelleProfile (xs.set (xs.idxOf "const" + 1) "Other", ys)) =
        none := by lem_rfl

end Options

namespace Order

theorem nativeEquations :
    orderEquations.mapM (Branch.read? (table isabelleProfile) isabelleProfile) =
      some (equations isabelleProfile) := by lem_rfl

theorem nativeSpec (e : X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) :
    ∃ bs, orderEquations.mapM (Branch.read? (table isabelleProfile) isabelleProfile) = some bs ∧
      Branch.Specifies (table isabelleProfile) (model e) base bs :=
  ⟨_, nativeEquations, specifies e isabelleProfile⟩

-- Replacing the LT projection with the GT projection is well typed
-- but does not match the prescribed equation.
private theorem wrongBranch :
    (orderEquations.head?.bind fun (xs, ys) =>
      (Branch.read? (table isabelleProfile) isabelleProfile (xs, ys.dropLast ++ ["0"])).map fun b =>
        Branch.fields (table isabelleProfile) isabelleProfile b ==
          Branch.fields (table isabelleProfile) isabelleProfile (law isabelleProfile false .lt)) =
            some false := by lem_rfl

end Order

run_elab do
  for thm in [``Order.nativeSpec, ``Options.nativeSpec, ``Options.wrongTheory, ``Order.wrongBranch] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
