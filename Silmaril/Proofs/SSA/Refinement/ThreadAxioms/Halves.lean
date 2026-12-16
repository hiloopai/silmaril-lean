module

public import Silmaril.SSA.Refinement.ThreadAxioms.Halves.Defs
import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

/-! The two-share instance of Neel Krishnaswami's G4 at the level of
interpreted syntax. See `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section

namespace SSA.Interpreted.Ref.ThreadAxioms.Halves.Proofs

open _root_.SSA.Ref Nom SepAlg Pool Refinement.OpenLock
open _root_.SSA.Std (Fml)
open scoped Pointwise ProdAlg
open SC.Std (model thr)

local instance : SepAlg (Part ℕ (Heap ℕ) (Fml ℕ)) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (Fml ℕ))).toSepAlg

private abbrev R : Fml ℕ := ⟨.emp, 0⟩
private abbrev resource (a b : ℕ) := shares (Heap ℕ) {a, b} ∅ R

private theorem parts {a b : ℕ} (ne : a ≠ b) :
    Join (cell (Heap ℕ) a (halfCell false R)) (cell (Heap ℕ) b (halfCell false R)) (resource a b) := by
  rw [resource, Correspondence.shares_two]
  simpa using join_comm (Pool.join_cell_cell2 (W := Heap ℕ) ne (halfCell false R) (halfCell false R))

private theorem parts_at {γ : (model ℕ).env vars} (ne : γ.2 ≠ γ.1.2) :
    let F : FmlIn (thr ℕ) vars := SC.Std.BodyIn.emp.fml 0
    Join (cellAt (1 / 2) (by norm_num) (by norm_num) false (.var .z) F γ)
      (cellAt (1 / 2) (by norm_num) (by norm_num) false (.var (.s .z)) F γ)
      (resource γ.2 γ.1.2) := by
  dsimp only
  rw [cellAt, cellAt, SC.Std.val_var_s, SC.Std.val_var_z, SC.Std.val_var_z]
  exact parts ne

private theorem from_pre {γ : (model ℕ).env vars} {q} (hq : q ∈ pre.sat γ) :
    γ.2 ≠ γ.1.2 ∧ q.1 = resource γ.2 γ.1.2 := by
  obtain ⟨ne, x, y, hx, hy, hj, _⟩ := hq
  rw [hx.1, hy.1] at hj
  exact ⟨ne, join_func hj (parts_at ne)⟩

private theorem mem_pre {γ : (model ℕ).env vars} (ne : γ.2 ≠ γ.1.2) :
    (resource γ.2 γ.1.2, Obs.none) ∈ pre.sat γ := by
  refine ⟨ne, (_, .none), (_, .none), ⟨rfl, rfl, SC.Std.thr_precise _⟩,
    ⟨rfl, rfl, SC.Std.thr_precise _⟩, parts_at ne, Obs.join_none_right _⟩

private theorem left_den (γ : (model ℕ).env vars) :
    left.den γ = pair γ.2 γ.1.2 (Tree.ret PUnit.unit) := by
  rw [left, CTm.den_acquire, CTm.den_acquire, Interpretation.val_lg, Interpretation.val_lg]
  rw [SC.Std.val_var_s, SC.Std.val_var_z, SC.Std.val_var_z]
  rfl

private theorem right_den (γ : (model ℕ).env vars) :
    right.den γ = pair γ.1.2 γ.2 (Tree.ret PUnit.unit) := by
  rw [right, CTm.den_acquire, CTm.den_acquire, Interpretation.val_lg, Interpretation.val_lg]
  rw [SC.Std.val_var_s, SC.Std.val_var_z, SC.Std.val_var_z]
  rfl

private theorem old {γ : (model ℕ).env vars} {q} (hq : q ∈ pre.sat γ)
    {D : Finset ℕ} (hD : supp γ ⊆ D) :
    EquivSRev (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) D (left.den γ) (right.den γ) q.1 := by
  obtain ⟨ne, eq⟩ := from_pre hq
  rw [left_den, right_den, eq]
  rcases γ with ⟨⟨u, b⟩, a⟩
  rw [supp_prod, supp_prod, supp_name a, supp_name b] at hD
  exact pair_old (hD (by simp)) (hD (by simp)) (supp_subset (fun _ _ => rfl)) ne

theorem valid : SC.CValidReg post left pre ∧ SC.CValidReg post right pre ∧ SC.PoolEqAt left right pre := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ q hq D hD _
    exact (old hq hD).1.safe.conseq (fun _ _ _ => ⟨∅, trivial⟩) (fun _ => subset_rfl)
  · intro γ q hq D hD _
    exact (old hq hD).1.safe'.conseq (fun _ _ _ => ⟨∅, trivial⟩) (fun _ => subset_rfl)
  · intro γ q hq D hD _
    exact ⟨(old hq hD).1.shows, (old hq hD).2.shows⟩

theorem incomparable :
    ∃ γ, ∃ q ∈ pre.sat γ, ∃ D : Finset ℕ, supp γ ⊆ D ∧ supp q.1 ⊆ D ∧
      ¬ ShowsStuckS (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) D (left.den γ) (right.den γ) q.1 ∧
      ¬ ShowsStuckS (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) D (right.den γ) (left.den γ) q.1 := by
  let γ : (model ℕ).env vars := ((PUnit.unit, 1), 0)
  have ne : γ.2 ≠ γ.1.2 := Nat.zero_ne_one
  let q := (resource γ.2 γ.1.2, Obs.none)
  have hq : q ∈ pre.sat γ := mem_pre ne
  let D := supp (𝔸 := ℕ) γ ∪ supp (𝔸 := ℕ) q.1
  have valid' := old hq (D := D) Finset.subset_union_left
  refine ⟨γ, q, hq, D, Finset.subset_union_left, Finset.subset_union_right, ?_, ?_⟩
  all_goals
    rw [left_den, right_den] at valid' ⊢
    have bad := pair_incomparable (M := (model ℕ).Mt) (D := D) (r := Tree.ret PUnit.unit)
      (SC.Std.thr_precise R) rfl ne
    intro h
  · exact bad.1 (Correspondence.order_iff.mpr ⟨valid'.1, h⟩)
  · exact bad.2 (Correspondence.order_iff.mpr ⟨valid'.2, h⟩)

end SSA.Interpreted.Ref.ThreadAxioms.Halves.Proofs
