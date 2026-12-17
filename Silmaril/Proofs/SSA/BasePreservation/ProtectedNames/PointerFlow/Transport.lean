module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.PointerFlow.Check
public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Replay

/-! Old keys and the return argument cannot reveal a protected name.
For visible outputs this excludes every live collision. -/

public section
namespace SSA.BasePreservation.PointerFlow.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape Visibility IsolatedCell ProtectedNames.Proofs
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)} {R : Assn (model N) Δ}
  {c : RTm (model N) Γ (.arr A) .reg} {m : Mode} {ε : Fx} (σ : Subst Γ Δ)

theorem output (δ : (model N).env Δ) {a : (model N).ty A} {w : Heap N}
    (q : NoChoice Q) (vis : ¬ Hidden Q ((model N).substEnv σ δ))
    (h : w ∈ ((freshExit Q).substS σ.lift).sat (δ, a))
    (arg : Disjoint (supp (𝔸 := N) a) (AddressTest.extra σ δ))
    (heap : NoIncoming (AddressTest.extra σ δ) w) :
    w ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, a) := by
  change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at h
  rw [Model.substEnv_lift] at h
  refine freshExit_move σ δ a w ?_ h
  obtain ⟨y, hy, k⟩ := (freshExit_iff _ a w).mp h
  intro x hx
  obtain ⟨live, inScope⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_union.mp (q.supp_le k live) with old | eq
  · exact old
  have eq := Finset.mem_singleton.mp eq
  subst x
  have extra : y ∈ AddressTest.extra σ δ := Finset.mem_sdiff.mpr ⟨inScope, hy⟩
  rcases (visible_iff q hy k live).mp vis with h | ⟨b, hb, link⟩
  · exact (Finset.disjoint_left.mp arg h extra).elim
  · have out : b ∉ AddressTest.extra σ δ := fun i => (Finset.mem_sdiff.mp i).2 hb
    have no := heap b _ out link
    rw [Val.supp_eq, Val.names_name, Finset.disjoint_singleton_left] at no
    exact (no extra).elim

theorem typed (hc : Checked c) (q : NoChoice Q)
    (ok : ∀ δ, (R.sat δ).Nonempty → ¬ Hidden Q ((model N).substEnv σ δ))
    (input : ∀ δ w, w ∈ R.sat δ → NoIncoming (AddressTest.extra σ δ) w)
    (d : Proven (.reg m (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) R ε)) :
    Proven (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) R ε) := by
  let g : Fence links Δ :=
    { Fence.extra links σ with
      allow := fun δ => (R.sat δ).Nonempty
      closed := fun π δ ⟨w, hw⟩ => ⟨π • w, R.smul_mem π δ w hw⟩ }
  have a : g.Good false (c.subst σ) := by
    intro δ _
    apply (safe_subst c σ δ).mpr
    exact checked hc _ (Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 h)
  have b := replay d g False.elim a
  refine recover σ (fun δ en => (detects_iff σ δ q).mpr (.inr (ok δ en))) (η := grade false) ?_ d
  refine .conseq (.narrowReg b (.arr ?_ (Fx.one_le _))) ?_
  · rintro ⟨δ, v⟩ w ⟨hw, ⟨en, hv⟩, h⟩
    exact output σ δ q (ok δ en) hw hv h
  · exact fun δ w h => ⟨h, ⟨w, h⟩, input δ w h⟩

variable {p : Parameters.Code N Γ} {t : RTm (model N) Γ (.arr p.A) .reg}

theorem equation (ht : Checked t) (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ)
    (d : Proven (subst (heapSubst N) p.typing σ))
    (e : Proven (.eqReg (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (t.subst σ) (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  have input (δ : (model N).env Δ) (w : Heap N) (hw : w ∈ (p.P.substS σ).sat δ) :
      NoIncoming (AddressTest.extra σ δ) w :=
    .of_disjoint (Finset.disjoint_sdiff.mono_left (Footprints.Owned.of_exact p.exactPre _ w hw))
  have b := (Endpoints.region (fun _ _ _ _ h => h) e).2
  exact Visibility.equation σ ok d (typed σ ht p.uniquePost (fun _ en => ok _ en) input b) e

theorem compare (ht : Checked t) (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p))
    (e : Proven (.eqReg (LTyR.arr p.A (freshExit p.Q) .one).wk p.c.wk t.wk (p.P.wk.and (Assn.fresh (A := Addr))))) :
    Proven (ProducerTest.fresh p) := by
  let τ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  let R := (p.P.wk (A := Addr)).and .fresh
  have le : R.Entails (p.P.substS τ) := by
    rintro ⟨γ, y⟩ w h
    change w ∈ p.P.sat ((model N).substEnv τ (γ, y))
    rw [Model.substEnv_ofRen, Model.renEnv_wk]
    exact h.1
  have input (δ : (model N).env (Addr :: Γ)) (w : Heap N) (hw : w ∈ R.sat δ) :
      NoIncoming (AddressTest.extra τ δ) w :=
    .of_disjoint (Finset.disjoint_sdiff.mono_left (Footprints.Owned.of_exact p.exactPre _ w (le δ hw)))
  have v := (Endpoints.region (fun _ _ _ _ h => h) e).2
  have old : Proven (.reg .part (.arr p.A ((freshExit p.Q).substS τ.lift) .one) (t.subst τ) R Fx.none) := by
    rw [wk_eq_subst] at v
    refine .narrowReg v (.arr ?_ (Fx.le_refl _))
    rintro ⟨⟨γ, x⟩, a⟩ w k
    change w ∈ (freshExit p.Q).sat ((model N).substEnv τ.lift ((γ, x), a))
    rw [Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk]
    exact k
  have b := typed τ ht p.uniquePost (fun δ ⟨w, hw⟩ => ok _ ⟨w, le δ hw⟩) input old
  rw [wk_eq_subst t] at e
  exact Visibility.fresh ok d b e

end SSA.BasePreservation.PointerFlow.Proofs
