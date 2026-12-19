module

public import Silmaril.SSA.WitnessElimination.Table.Defs
import Silmaril.Proofs.SSA.WitnessElimination.TableSorts

/-! # Exact residual of the typed existential rule

Independent work on Neel Krishnaswami's *ssa-v2*, base §4.11.
Use `RuleCorrespondence.baseSpecs` to retain the printed heap rules.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-elimination.md`. -/

public section
namespace SSA.WitnessElimination.Table
open Ref SSA.Std Nom RecordSaturation BaseRuleRepair HandlerChains HeapTypicality WitnessPackets.Fresh
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: Y :: Γ)} {T : Specs (model N)}

/-- For the same clients, exits and table, restrict to the components
surviving the three tests. No binary hypothesis is needed. -/
theorem core_iff (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P .none))
    (es : List (Tm sig .pure Γ Y)) :
    Der (extended T) (effects N) (.eqLab L t u (.arr A (hidden P) .none)) ↔
      Der (extended T) (effects N) (.eqLab L t u (.arr A (core P es) .none)) :=
  Proofs.core_iff d es

/-- Any failure must survive on actual inputs after every list. -/
theorem inhabited (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P .none))
    (es : List (Tm sig .pure Γ Y))
    (bad : ¬ Der (extended T) (effects N) (.eqLab L t u (.arr A (hidden P) .none))) :
    ∃ γ x w, w ∈ (core P es).sat (γ, x) :=
  Proofs.inhabited d es bad

/-- Check availability of an outside name and a uniform bound on
unsupplied dangling names only on the reduced domain. -/
theorem fresh_on_core {b : SBase} {φ : Fx} {P : Assn (model N) (A :: .base b :: Γ)}
    (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P φ))
    (c : Code N A) (es : List (Tm sig .pure Γ (.base b))) (n : ℕ)
    (h : ∀ γ x w, w ∈ (core P es).sat (γ, x) →
      (∃ y, w ∈ P.sat ((γ, y), x) ∧ ¬ supp (𝔸 := N) y ⊆ supp ((γ, x), w)) ∧
      (exceptions P γ x w).card ≤ n) :
    TypedEquation (extended T) (effects N) L t u (.arr A (hidden P) φ) :=
  Proofs.fresh_on_core d c es n h

/-- The value context, witness sort and equation table stay fixed. -/
theorem failure_iff : Failure T Γ Y ↔ Test T Γ Y := Proofs.failure_iff

/-- The tested context may vary. A sum needs the released binary
test, and a product may extend the old context. -/
theorem all_failure_iff (T : Specs (model N)) :
    (∃ Γ Y, Failure T Γ Y) ↔ (∃ Γ, Test T Γ RecordObstruction.Bit) ∨ (∃ Γ b, Test T Γ (.base b)) :=
  Proofs.all_failure_iff T

/-- Use the single-entry test at an arbitrary nested record. -/
theorem of_no_test {r s : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (Y :: Γ) k}
    (ok : ¬ Test T Γ Y) (d : TypedEquation (extended T) (effects N) L.wk r.wk s.wk B) :
    TypedEquation (extended T) (effects N) L r s B.ex :=
  Proofs.of_no_test ok d

end SSA.WitnessElimination.Table
