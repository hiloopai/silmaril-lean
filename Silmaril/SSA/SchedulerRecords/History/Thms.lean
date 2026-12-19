module

public import Silmaril.SSA.SchedulerRecords.History.Defs
public import Silmaril.SSA.SchedulerRecords.Observable.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.History
import Silmaril.SSA.RuleCorrespondence.Heap

/-! # Observable mixed replies, including a use of the heap read equation

Independent clients for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.History
open Ref SSA.Std ReturningRecords.Scheduler Nom
open ReturningRecords.Example (Loc K)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

open RuleCorrespondence BasePreservation.Escape SepAlg
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
variable (n : ℕ) (F : Assn (model ℕ) (Loc :: Γ))

/-- Both programs are total under any known numeral, including the wrong one. -/
theorem all_typed (r : Bool) : Proven (.lab .tot exits (term r) (.arr Loc (input n F) .none)) :=
  Proofs.all_typed n F r

/-- Exit tags identify both replies independently of the actual contents. -/
theorem observable {M : LTyR I Γ K}
    (h : ∀ γ x w, w ∈ M.at γ x → w ∈ (input n F).sat (γ,x)) :
    Observable M (tree true) (tree false) := Proofs.observable n F h

/-- Compare the read with a constant using the typed heap rule. -/
theorem side (φ : Fx) : H (.eqLab exits (term true) (term false) (.arr Loc (input 0 F) φ)) :=
  Proofs.side F φ

/-- The mixed reply reads the rooted zero. The other cell has either color. -/
theorem joined (φ ψ : Fx) :
    H (.eqLab exits (term true) (term false) ((record 0 φ).meet (record 1 ψ))) :=
  Proofs.joined φ ψ

/-- Hide the key of the other cell. -/
theorem hide (φ : Fx) :
    H (.eqLab (exits (Γ := [])) (term true) (term false) (LTyR.arr Loc (input 0 Example.keyed) φ).ex) :=
  Proofs.hide φ

theorem sample (φ : Fx) :
    (Heap.single 6 (.num 0)).set 9 (.num n) ∈ (record n φ).at () 6 := Proofs.sample n φ

/-- Changing the rooted cell to one defeats the comparison. Uniform
resolution to either reply still yields an empty-table equation. -/
theorem uniform (b : Bool) :
    Proven (.eqLab exits (resolve b (term true)) (resolve b (term false)) wrong) := Proofs.uniform b

theorem mismatch : ¬ AgreeLab (term true) (term false) wrong := Proofs.mismatch

theorem reject : ¬ H (.eqLab exits (term true) (term false) wrong) :=
  fun d => mismatch (base_sound d).2.2

end SSA.SchedulerRecords.History
