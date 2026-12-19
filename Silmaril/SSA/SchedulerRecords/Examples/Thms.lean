module

public import Silmaril.SSA.SchedulerRecords.Examples.Defs
public import Silmaril.SSA.SchedulerRecords.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.SSA.HandlerChains.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Runs

/-! # One-cell meet and hiding through unrelated ghost cuts

Independent clients of Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Example
open Ref SSA.Std ReturningRecords.Scheduler Nom
open ReturningRecords.Example (Loc K)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

open BasePreservation.Escape RuleCorrespondence

/-- The outer projections and tag senders can differ. -/
theorem normal (b : Bool) : LEqv (program (Γ := Γ) b) (scheduled (impl b)) :=
  Proofs.normal b

theorem tags_differ (n : ℕ) (φ : Fx) :
    ¬ AgreeLab (realize I (send false)) (realize I (send true)) (inputs n φ) :=
  Proofs.tags_differ n φ

/-- The right reply has a returning recursive implementation. -/
theorem check (M : LTyR I Γ K) : HeapBranches M (impl false) (impl true) := Proofs.check M

/-- Either implementation may be used after the guard on the input slice. -/
theorem cut (P : Assn I (Loc :: Γ)) (c : Bool) (φ : Fx) :
    Proven (.eqLab exits (term false) (middle P c) (.arr Loc P φ)) ∧
    Proven (.eqLab exits (middle P c) (term true) (.arr Loc P φ)) :=
  Proofs.cut P c φ

/-- There is no typing on the union at any exits of the given shape. -/
theorem no_reuse (n : ℕ) (b : Bool) (m : Mode) (φ : Fx) (X : LTyR I [] K) :
    ¬ Proven (.lab m X (middle (RecordBasis.Example.cell n) b) (.arr Loc HandlerChains.Cells.both φ)) :=
  Proofs.no_reuse n b m φ X

/-- The supplied comparisons go through different guarded labels. -/
theorem joined (φ ψ : Fx) :
    Proven (.eqLab exits (term false) (term true) ((inputs 0 φ).meet (inputs 1 ψ))) :=
  Proofs.joined φ ψ

/-- Lift this particular derivation to the typed heap table. -/
theorem with_heap (φ ψ : Fx) : Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
    (.eqLab exits (term false) (term true) ((inputs 0 φ).meet (inputs 1 ψ))) :=
  HandlerChains.extend (baseSpecs ℕ) (joined φ ψ)

theorem hidden_key : RecordSaturation.hidden keyed = HandlerChains.Cells.both := Proofs.hidden_key

/-- The witness occurs in the cut's guard. Neither endpoint needs it. -/
theorem hide (φ : Fx) :
    Proven (.eqLab (exits (Γ := [])) (term false) (term true) (LTyR.arr Loc keyed φ).ex) :=
  Proofs.hide φ

theorem needs_key : Heap.single 9 (.num 0) ∈ keyed.sat (((), 9), 6) ∧
    Heap.single 9 (.num 0) ∉ keyed.sat (((), 8), 6) := Proofs.needs_key

/-- Both programs can return the argument unchanged or allocate a fresh
cell. The two outcomes are distinct even modulo name binding. -/
theorem sample (n : ℕ) (b : Bool) :
    let w := Heap.single 9 (.num n)
    let o := Res.mk ∅ (6, w)
    let a := Res.mk {10} (10, w.set 10 (.name 6))
    o ≠ a ∧ (model ℕ).M.ExitsTo ((term (Γ := []) b).den () 6) w o ∧
      (model ℕ).M.ExitsTo ((term (Γ := []) b).den () 6) w a :=
  Proofs.sample n b

end SSA.SchedulerRecords.Example
