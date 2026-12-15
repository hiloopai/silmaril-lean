module

public import Silmaril.SSA.SSANesting.Finite.Typed.Defs
import Silmaril.Proofs.SSA.SSANesting.Finite.Typed.Check

/-! Executable typed nesting test for Neel Krishnaswami’s ordinary SSA. -/

public section

namespace SSA.Ord.Iface

open scoped NestingCheck

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L}

/-- No finiteness or type-equality assumptions on the signature. -/
theorem checkNesting_iff : P.checkNesting = true ↔ P.flow.UseFresh ∧ P.flow.Nesting :=
  Proofs.checkNesting_iff

/-- Decide whether the entire reachable table has a typed dominance derivation. -/
theorem checkNesting_iff_derives (hr : ∀ b, P.flow.Reach (some b)) :
    P.checkNesting = true ↔ ∃ D, P.Derives (fun _ => True) D :=
  Proofs.checkNesting_iff_derives hr

/-- The parent search succeeds for every reachable label on an accepted interface. -/
theorem findNestParent_eq (b : Lab P.N) (hr : P.flow.Reach (some b))
    (h : P.checkNesting = true) : P.findNestParent b = some (P.flow.nestingTree b) :=
  Proofs.findNestParent_eq b hr h

/-- The computed parents, with the reachability proofs erased, are precisely
those of a typed derivation for the surviving table. -/
theorem checked_reachable_tree (h : P.checkNesting = true) :
    P.Derives (fun b => P.flow.Reach (some b)) P.flow.reachableFlow.nestingTree ∧
      ∀ b : {b // P.flow.Reach (some b)},
        P.findNestParent b.val = some ((P.flow.reachableFlow.nestingTree b).map Subtype.val) :=
  Proofs.checked_reachable_tree h

end SSA.Ord.Iface
