module

public import Silmaril.Proofs.SSA.SchedulerRecords.Packet
import Silmaril.SSA.RuleCorrespondence.Heap

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.History.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom
open ReturningRecords.Example (Loc K)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

open RuleCorrespondence BasePreservation.Escape SepAlg
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
variable (n : ℕ) (F : Assn (model ℕ) (Loc :: Γ))

theorem plain (r : Bool) : WitnessCuts.Nonallocating (term (Γ := Γ) r) := by
  refine ⟨tree r, ?_, ?_⟩
  · cases r <;> dsimp [tree, second, leaf, scheduled, route, jump, emit, ConcurrentSyntax.Within, K] <;> simp
  · cases r <;> rfl

private theorem fits {γ : (model ℕ).env Γ} {x : ℕ} {w : Heap ℕ}
    (h : w ∈ (input 0 F).sat (γ,x)) : w ∈ (input 0 .top).sat (γ,x) := by
  obtain ⟨a, b, c, _, j⟩ := h
  exact ⟨a, b, c, trivial, j⟩

theorem joined (φ ψ : Fx) :
    H (.eqLab exits (term true) (term false) ((record 0 φ).meet (record 1 ψ))) := by
  have ok : Observable ((record 0 φ).meet (record 1 ψ)) (tree true) (tree false) := by
    refine observable 0 .top ?_
    intro γ x w h
    rw [LTyR.at_meet] at h
    rcases h with h | h
    · exact fits _ h
    · exact fits _ h
  exact ok.meet_heap (plain true) (plain false) (side _ φ) (side _ ψ)

private theorem term_wk (r : Bool) (Y : sig.Ty) :
    (term (Γ := Γ) r).wk (A := Y) = term r := by
  cases r <;> dsimp [term, tree, second, scheduled, leaf, emit, route, jump, realize,
    RTm.wk, RTm.ren, Tm.ren, bit, number, Ren.lift] <;> simp

theorem hide (φ : Fx) :
    H (.eqLab (exits (Γ := [])) (term true) (term false) (LTyR.arr Loc (input 0 Example.keyed) φ).ex) := by
  let B := LTyR.arr Loc (input 0 Example.keyed) φ
  have ok : Observable B.ex (tree true) (tree false) := by
    refine observable 0 .top ?_
    intro γ x w h
    rw [LTyR.at_ex] at h
    obtain ⟨y, a, b, c, _, j⟩ := h
    refine ⟨a, b, ?_, trivial, j⟩
    dsimp [pt, number] at c ⊢
    simp only [Model.val] at c ⊢
    exact c
  apply ok.ex_heap (plain true) (plain false)
  change H (.eqLab (exits (Γ := [])).wk (term true).wk (term false).wk B)
  rw [term_wk, term_wk]
  exact side Example.keyed φ

theorem sample (φ : Fx) :
    (Heap.single 6 (.num 0)).set 9 (.num n) ∈ (record n φ).at () 6 := by
  refine ⟨Heap.single 6 (.num 0), Heap.single 9 (.num n), ?_, ⟨9, rfl⟩, Heap.join_single (by simp) _⟩
  dsimp [pt, number]
  simp only [Model.val]
  rfl

private theorem diagonal (r b : Bool) :
    Proven (.eqLab exits (resolve b (term r)) (realize I (leaf false b b)) wrong) := by
  let p := fun z => realize I (second (Γ := []) r z)
  have h := all_typed (Γ := []) 1 .emp r
  have x := peel (p := p) h b
  have y := peel (p := fun c => realize I (leaf r b c)) (branches (p := p) h b) b
  have e := x.transLab y
  cases b <;> cases r <;> exact e

theorem uniform (b : Bool) :
    Proven (.eqLab exits (resolve b (term true)) (resolve b (term false)) wrong) :=
  (diagonal true b).transLab (diagonal false b).symmLab

end SSA.SchedulerRecords.History.Proofs
