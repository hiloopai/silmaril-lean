module

public import Silmaril.SSA.BasePreservation.VisibleModel.Defs

/-! # Which keys can have competing ownerships?

Independent proofs for Neel Krishnaswami's original *ssa-v2* heap.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.VisibleModel.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits InlineModel IsolatedCell
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)}

/-- A failed detection supplies two splits of the very same heap. The
witness of the rejected split must be the single added parameter. -/
private theorem crossing (q : NoChoice Q) {γ : (model N).env Γ} (φ : Fx) {z : N}
    (hz : z ∉ supp γ) (hh : Hidden Q γ) :
    Cross z emp ((LTyR.arr A (freshExit Q) φ).post γ) ((LTyR.arr A (freshExit Q) φ).post γ) := by
  let τ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  let δ : (model N).env (Addr :: Γ) := (γ, z)
  have old : (model N).substEnv τ δ = γ := by
    rw [Model.substEnv_ofRen, Model.renEnv_wk]
  have names : supp (𝔸 := N) δ = supp γ ∪ {z} := by
    change supp (𝔸 := N) (γ, z) = _
    rw [supp_prod, supp_name]
  have bad : ¬ Detects Q τ δ := by
    rw [detects_iff τ δ q, old, names]
    exact fun e => e.elim (fun sub => hz (sub (Finset.mem_union_right _ (Finset.mem_singleton_self z)))) (· hh)
  unfold Detects at bad
  push Not at bad
  obtain ⟨a, v, w, f, g, t, hv, hw, j, i, no⟩ := bad
  have val (b : N) (x : Heap N) :
      x ∈ (Q.substS τ.lift.lift).sat ((δ, b), a) ↔ x ∈ Q.sat ((γ, b), a) := by
    change x ∈ Q.sat ((model N).substEnv τ.lift.lift ((δ, b), a)) ↔ _
    rw [Model.substEnv_lift, Model.substEnv_lift, old]
  change w ∈ (freshExit Q).sat ((model N).substEnv τ.lift (δ, a)) at hw
  rw [Model.substEnv_lift, old] at hw
  obtain ⟨b, hb, k⟩ := (freshExit_iff γ a w).mp hw
  have e : b = z := by
    by_contra ne
    apply no
    refine (freshExit_iff δ a w).mpr ⟨b, ?_, (val b w).mpr k⟩
    rw [names, Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hb, ne⟩
  subst b
  have zw := ((hidden_iff q hz k).mp hh).1
  obtain ⟨y, hy, u⟩ := (freshExit_iff δ a v).mp hv
  rw [val] at u
  rw [names, Finset.mem_union, Finset.mem_singleton, not_or] at hy
  have nv : z ∉ v.dom := by
    intro p
    have mem : z ∈ supp (a, v) := by
      rw [supp_prod]
      exact Finset.mem_union_right _ (Heap.dom_subset_supp v p)
    exact hy.2 (Finset.mem_singleton.mp ((Finset.mem_union.mp (q.supp_le u mem)).resolve_left hz)).symm
  have h : z ∈ t.dom := by rw [Heap.join_dom i]; exact Finset.mem_union_right _ zw
  rw [Heap.join_dom j, Finset.mem_union] at h
  exact ⟨a, v, w, f, g, t, (freshExit_iff γ a v).mpr ⟨y, hy.1, u⟩, hw, join_comm j, join_comm i,
    ⟨f, join_comm (join_emp _)⟩, ⟨g, join_comm (join_emp _)⟩, h.resolve_right nv, Heap.not_mem_right (join_comm i) zw⟩

theorem cross_iff (q : NoChoice Q) (γ : (model N).env Γ) (φ : Fx) (z : N) :
    Cross z emp ((LTyR.arr A (freshExit Q) φ).post γ) ((LTyR.arr A (freshExit Q) φ).post γ) ↔
      z ∉ supp γ ∧ Hidden Q γ := by
  refine ⟨fun h => ⟨fun hz => no_cross φ q hz h, ?_⟩, fun h => crossing q φ h.1 h.2⟩
  by_contra vis
  obtain ⟨a, v, w, f, g, s, hv, hw, j, i, _, _, hx, hy⟩ := h
  obtain rfl := Visibility.precise q vis hv hw (join_comm j) (join_comm i)
  exact hy (join_cancel (join_comm j) (join_comm i) ▸ hx)

theorem clear_iff (q : NoChoice Q) (σ : Subst Γ Δ) (R : Assn (model N) Δ) (φ : Fx) (k : Keys Δ) :
    k.Clear (enabledExit σ Q R φ) ↔
      ∀ δ, (R.sat δ).Nonempty → (k.read δ).2.1 ∉ supp ((model N).substEnv σ δ) →
        ¬ Hidden Q ((model N).substEnv σ δ) := by
  have active (δ : (model N).env Δ) (en : (R.sat δ).Nonempty) :
      (enabledExit σ Q R φ).post δ = (LTyR.arr A (freshExit Q) φ).post ((model N).substEnv σ δ) := by
    apply Set.ext
    rintro ⟨a, w⟩
    change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) ∧ (R.sat δ).Nonempty ↔ _
    rw [Model.substEnv_lift]
    exact and_iff_left en
  constructor
  · intro c δ en hz bad
    apply c δ
    rw [active δ en]
    exact (cross_iff q _ φ _).mpr ⟨hz, bad⟩
  · intro c δ x
    obtain ⟨_, _, _, hv, _⟩ := x.varies
    have en : (R.sat δ).Nonempty := hv.2
    rw [active δ en, cross_iff q] at x
    exact c δ en x.1 x.2

end SSA.BasePreservation.VisibleModel.Proofs
