module

public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}

variable {v : Transition Γ A B} {γ : I.env Γ} {a b : I.ty A} {y y' : I.ty B}

theorem exit_value (h : Ends I v γ y a) (he : I.val v (γ, a) = .inl y') : y' = y := by
  cases h with
  | exit hh => exact Sum.inl.inj (he.symm.trans hh)
  | step hh _ => exact (Sum.inl_ne_inr (he.symm.trans hh)).elim

theorem next (h : Ends I v γ y a) (he : I.val v (γ, a) = .inr b) : Ends I v γ y b := by
  cases h with
  | exit hh => exact (Sum.inr_ne_inl (he.symm.trans hh)).elim
  | step hh h => exact Sum.inr.inj (hh.symm.trans he) ▸ h

theorem smul_path (π : FinPerm N) (h : Ends I v γ y a) :
    Ends I v (π • γ) (π • y) (π • a) := by
  induction h with
  | exit h => exact .exit ((I.val_smul π v (γ, _)).trans (congrArg (π • ·) h))
  | step h _ ih => exact .step ((I.val_smul π v (γ, _)).trans (congrArg (π • ·) h)) ih

private theorem round (v : Transition Γ A B) (γ : I.env Γ) (a : I.ty A) :
    (realize I (body v)).den γ a = Tree.ret (I.val v (γ, a)) := by
  simp only [body, realize, RTm.den]
  cases I.val v (γ, a) <;> simp only [Model.val, Model.var]

private theorem iterates (h : Ends I v γ y a) :
    Tree.dagger ((realize I (body v)).den γ) a = Tree.ret y := by
  induction h with
  | exit h => rw [Tree.dagger_fix, round, h, Tree.ret_bind]; rfl
  | step h _ ih => exact (Tree.dagger_of_silent_step ((round v γ _).trans (congrArg _ h))).trans ih

theorem den_ret {x : Tm S .pure Γ A} (h : Ends I v γ y (I.val x γ)) :
    (realize I (run v x)).den γ = Tree.ret y := by
  change Tree.bind (Tree.dagger _ _) Tree.ret = _
  rw [Tree.bind_ret]
  exact iterates h

theorem den_bot {x : Tm S .pure Γ A} (h : ¬ ∃ y, Ends I v γ y (I.val x γ)) :
    (realize I (run v x)).den γ = ⊥ := by
  change Tree.bind (Tree.dagger ((realize I (body v)).den γ) (I.val x γ)) Tree.ret = _
  rw [Tree.bind_ret]
  by_contra ne
  obtain ⟨z, hs, last, _⟩ := Tree.dagger_ne_bot ne
  cases he : I.val v (γ, z) with
  | inr b => exact last b ((round v γ z).trans (congrArg _ he))
  | inl y =>
    have path {a b} (hs : Tree.Silent ((realize I (body v)).den γ) a b) :
        Ends I v γ y b → Ends I v γ y a := by
      induction hs with
      | refl => exact id
      | step h _ ih => exact fun p => .step (Tree.ret_inj ((round v γ _).symm.trans h)) (ih p)
    exact h ⟨y, path hs (.exit he)⟩

/-- The empty frame reflects paths, including their returned values. -/
theorem reflects {C : S.Ty} {u : Transition Γ C B} {x : Tm S .pure Γ A} {z : Tm S .pure Γ C}
    {P : Assn I Γ} (h : AgreeReg (realize I (run v x)) (realize I (run u z)) P)
    (hp : (P.sat γ).Nonempty) (hy : Ends I v γ y (I.val x γ)) : Ends I u γ y (I.val z γ) := by
  obtain ⟨w, hw⟩ := hp
  have hh := h γ w hw SepAlg.emp w (SepAlg.join_emp w)
  rw [den_ret hy, Machine.out_ret] at hh
  by_cases ex : ∃ y', Ends I u γ y' (I.val z γ)
  · obtain ⟨y', he⟩ := ex
    rw [den_ret he, Machine.out_ret] at hh
    have heq := Option.some.inj (Set.singleton_injective (Option.some.inj hh))
    have : y = y' := (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty heq).1).1
    rwa [this]
  · rw [den_bot ex, Machine.out_bot] at hh
    cases Set.singleton_injective (Option.some.inj hh)

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
