module

public import Silmaril.Logic.Lem.Shallow.Targets
public import Silmaril.Logic.Lem.Pattern.Partial.MachineValue.Thms
public import Silmaril.Logic.Lem.Pattern.Partial.OptionMap.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Read the installed PPC bodies in both logical target models -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial
open Core
open HOL4.FromLem.Family (Vocabulary)
open scoped Shallow

set_option maxRecDepth 60000
variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

-- Canonicalizing the empty substitution cannot change the inferred
-- monomorphic hint. Positive arities bypass this branch.
example {n} (a : Ty 0) :
    a.subst (Elaboration.rigidArgs (n := n) Fin.elim0) = a.subst Fin.elim0 := by
  rw [Elaboration.rigidArgs_eq]

example {m n} (ns : Elaboration.Namespace) (path key : Elaboration.Key) (args : Fin (m+1) → Ty n) :
    Elaboration.constructorArgs ns path key args = args := rfl

example {n} (ns : Elaboration.Namespace) (path key : Elaboration.Key) (args : Fin 0 → Ty n)
    (ordinary : ns.constructorAt path = none) :
    Elaboration.constructorArgs ns path key args = args := by
  unfold Elaboration.constructorArgs
  rw [ordinary]
  rfl

private def diagnostic {α : Type _} : Elaboration.Check α → Option String
  | .error e => some e.message
  | .ok _ => none

namespace OptionMap

example :
    diagnostic (Elaboration.linkFilesWith (plan t ok).rules (plan t ok).types
      (guide.orElse (plan t ok).hooks) files.val) = some "pattern coverage unproved" := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem saved : ((linked t ok).development.world.bodyAt (ref t ok).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

/-- The exact image and finite-fold laws therefore hold in both models. -/
theorem targets (B : Vocabulary 2) (δ : TyEnv 2) :
    observe t ok δ ((ref t ok).readHOL4 (saved t ok) B "set_option_map" δ) = setOptionMap t ok δ ∧
    observe t ok δ ((ref t ok).readIsabelle (saved t ok) δ) = setOptionMap t ok δ :=
  ⟨congrArg (observe t ok δ) ((ref t ok).readHOL4_eq ..),
   congrArg (observe t ok δ) ((ref t ok).readIsabelle_eq ..)⟩

end OptionMap
namespace MachineValue

example :
    diagnostic (Elaboration.linkFilesWith (plan t ok).rules (plan t ok).types
      (plan t ok).hooks files.val) = some "pattern coverage unproved" := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem unop_saved : ((linked t ok).development.world.bodyAt (unRef t ok).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem binop_saved : ((linked t ok).development.world.bodyAt (binRef t ok).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem det_saved : ((linked t ok).development.world.bodyAt (detRef t ok).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem subst_saved : ((linked t ok).development.world.bodyAt (subRef t ok).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem unop_targets (B : Vocabulary 0) :
    (unRef t ok).readHOL4 (unop_saved t ok) B "unop" Fin.elim0 = unop t ok ∧
    (unRef t ok).readIsabelle (unop_saved t ok) Fin.elim0 = unop t ok :=
  ⟨(unRef t ok).readHOL4_eq .., (unRef t ok).readIsabelle_eq ..⟩

theorem binop_targets (B : Vocabulary 1) (A : HOL.Pointed) :
    (binRef t ok).readHOL4 (binop_saved t ok) B "binop" (fun _ => A) = binop t ok A ∧
    (binRef t ok).readIsabelle (binop_saved t ok) (fun _ => A) = binop t ok A :=
  ⟨(binRef t ok).readHOL4_eq .., (binRef t ok).readIsabelle_eq ..⟩

theorem determined_targets (B : Vocabulary 0) :
    (detRef t ok).readHOL4 (det_saved t ok) B "is_determined" Fin.elim0 = isDetermined t ok ∧
    (detRef t ok).readIsabelle (det_saved t ok) Fin.elim0 = isDetermined t ok :=
  ⟨(detRef t ok).readHOL4_eq .., (detRef t ok).readIsabelle_eq ..⟩

theorem subst_targets (B : Vocabulary 0) :
    observe t ok ((subRef t ok).readHOL4 (subst_saved t ok) B "subst_var" Fin.elim0) = substVar t ok ∧
    observe t ok ((subRef t ok).readIsabelle (subst_saved t ok) Fin.elim0) = substVar t ok :=
  ⟨congrArg (observe t ok) ((subRef t ok).readHOL4_eq ..),
   congrArg (observe t ok) ((subRef t ok).readIsabelle_eq ..)⟩

end MachineValue
end Silmaril.Logic.Lem.Pattern.Partial
