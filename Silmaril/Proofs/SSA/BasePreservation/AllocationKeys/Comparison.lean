module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Replay

/-! An allocated witness is fresh if no extra ambient key is owned.
The other names in the heap, including stored pointers, are irrelevant. -/

public section
namespace SSA.BasePreservation.AllocationKeys.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
  {u : RTm (model N) Δ (.arr A) .reg} {ε : Fx} {p : Code N Γ}
  (σ : Subst Γ Δ)

theorem retype (hp : Footprints.Owned P) (hq : Allocated P Q) (h : Check false u)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) u (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) u (P.substS σ) Fx.nbOnly) := by
  let g := Keys.extra (N := N) σ
  have t := Der.frameReg (total d g h) (Assn.emp.and (CallDomain.enabled (P.substS σ)))
  refine .subEffectReg (.conseq (.narrowReg t (.arr ?_ (Fx.one_le _))) ?_)
    ⟨False.elim, False.elim, fun _ => trivial⟩
  · rintro ⟨δ, a⟩ w ⟨x, _, ⟨k, hs⟩, ⟨rfl, en⟩, j⟩
    rw [join_func j (join_emp x)]
    change x ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at k
    rw [Model.substEnv_lift] at k
    obtain ⟨y, hy, hx⟩ := (freshExit_iff _ a x).mp k
    have key := hq _ en y a x hy hx
    refine (freshExit_iff δ a x).mpr ⟨y, fun i => Finset.disjoint_left.mp hs key (Finset.mem_sdiff.mpr ⟨i, hy⟩), ?_⟩
    change x ∈ Q.sat ((model N).substEnv σ.lift.lift ((δ, y), a))
    rw [Model.substEnv_lift, Model.substEnv_lift]
    exact hx
  · intro δ w k
    refine ⟨w, emp, ⟨k, ?_⟩, ⟨rfl, w, k⟩, join_emp w⟩
    exact Finset.disjoint_left.mpr fun _ i j => (Finset.mem_sdiff.mp j).2 (hp _ w k (Heap.dom_subset_supp w i))

theorem allocated (h : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ) : Allocated p.P p.Q :=
  fun γ en _ _ _ hy hx => ((IsolatedCell.hidden_iff p.uniquePost hy hx).mp (h γ en)).1

theorem equation {v : RTm (model N) Γ (.arr p.A) .reg} (e : ChangeExits.Edit p.c v)
    (hq : Allocated p.P p.Q) (check : Check false v)
    (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Code.typing, subst, ctx, csubst] at d
  obtain ⟨a, b⟩ := (e.subst σ).apply d
  have t := retype σ (Footprints.Owned.of_exact p.exactPre) hq (reindex check σ) a
  exact ProducerTest.alternative σ (ε := Fx.nbOnly) trivial t b

theorem trial {v : RTm (model N) Γ (.arr p.A) .reg} (e : ChangeExits.Edit p.c v)
    (hq : Allocated p.P p.Q) (h : Check false v) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) := by
  let q : Code N Γ := { p with ε := .nbOnly, nb := trivial }
  have k : Proven (wk Addr q.typing) := ProtectedNames.trial_iff.mp d
  apply (ProducerTest.fresh_iff (p := q) (ProtectedNames.original d)).mp
  rw [← wk_subst] at k ⊢
  exact equation (p := q) _ e hq h k

end SSA.BasePreservation.AllocationKeys.Proofs
