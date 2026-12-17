module

public import Silmaril.Proofs.SSA.BasePreservation.VisibleModel.Ownership

/-! # Excluding a changed number in a reserved cell

Independent proofs for Neel Krishnaswami's original *ssa-v2* heap.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.VisibleModel.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits InlineModel IsolatedCell
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)}

variable {φ ε : Fx} {r : RTm (model N) Δ (.arr A) .reg} {R : Assn (model N) Δ}

theorem fixed (q : NoChoice Q) (σ : Subst Γ Δ) (k : Keys Δ) (n : ℕ)
    (vis : ∀ δ, (R.sat δ).Nonempty → (k.read δ).2.1 ∉ supp ((model N).substEnv σ δ) →
      ¬ Hidden Q ((model N).substEnv σ δ))
    (t : Proven (.reg .tot ((LTyR.arr A (freshExit Q) φ).substS σ) r R ε)) :
    ValidReg .tot (((LTyR.arr A (freshExit Q) φ).substS σ).star (k.cells (some n)))
      (instrument k r) (R.star (k.cells (some n))) ε := by
  let L := (LTyR.arr A (freshExit Q) φ).substS σ
  have atArg (δ : (model N).env (A :: Δ)) :
      ((freshExit Q).substS σ.lift).sat δ = (freshExit Q).sat ((model N).substEnv σ δ.1, δ.2) := by
    obtain ⟨δ, a⟩ := δ
    change (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) = _
    rw [Model.substEnv_lift]
  let F := Assn.emp.and (CallDomain.enabled R)
  have u : Proven (.reg .tot (L.star F) r R ε) :=
    .conseq (t.frameReg F) (fun _ w h => ⟨w, emp, h, ⟨rfl, ⟨w, h⟩⟩, join_emp _⟩)
  have en : SubD (enabledExit σ Q R φ) (L.star F) := by
    refine .arr ?_ (Fx.le_refl _)
    rintro δ _ ⟨v, _, hv, ⟨rfl, h⟩, j⟩
    rw [join_func j (join_emp v)]
    exact ⟨(atArg δ).symm ▸ hv, h⟩
  have keep := fixed_total (u.narrowReg en) k ((clear_iff q σ R φ k).mpr vis) n
  have sub : SubD L (enabledExit σ Q R φ) := by
    refine .arr ?_ (Fx.le_refl _)
    intro δ w h
    exact (atArg δ) ▸ h.1
  exact ValidReg.narrow Std.equivariant keep (sub.star _).sound

variable {p : Parameters.Code N Γ}

theorem preserves (t : Proven (ProtectedNames.trial p))
    (vis : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ) (k : Keys (Addr :: Γ)) (n : ℕ) :
    let L := (LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)
    let R := (p.P.wk (A := Addr)).and .fresh
    ValidReg .tot (L.star (k.cells (some n))) (instrument k p.c.wk) (R.star (k.cells (some n))) Fx.nbOnly := by
  dsimp only
  unfold ProtectedNames.trial at t
  rw [LTyR.wk_eq_ren, ← LTyR.substS_ofRen] at t ⊢
  refine fixed p.uniquePost (Subst.ofRen Ren.wk) k n ?_ t
  rintro ⟨γ, z⟩ ⟨w, h, _⟩ _
  rw [Model.substEnv_ofRen, Model.renEnv_wk]
  exact vis γ ⟨w, h⟩

theorem no_writer (t : Proven (ProtectedNames.trial p))
    (vis : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (k : Keys (Addr :: Γ)) {R : Assn (model N) (Addr :: Γ)}
    (u : R.Entails (p.P.wk.and .fresh))
    {γ : (model N).env (Addr :: Γ)} (h : ((R.star (k.cells (some 0))).sat γ).Nonempty)
    (M : LTyR (model N) (Addr :: Γ) (.arr p.A)) (ε : Fx) :
    ¬ ValidReg .tot (M.star (k.cells (some 1))) (instrument k p.c.wk)
      (R.star (k.cells (some 0))) ε := by
  intro writer
  have pr := (preserves t vis k 0).forget.conseq (Assn.star_mono_left u (k.cells (some 0)))
  exact separate k writer pr h (t.conseq u).forgetReg.reflReg

end SSA.BasePreservation.VisibleModel.Proofs
