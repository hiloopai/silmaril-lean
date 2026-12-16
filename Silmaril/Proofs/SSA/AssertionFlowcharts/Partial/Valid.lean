module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Acts
public import Silmaril.Proofs.SSA.AssertionFlowcharts.Partial.Replace

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial.Proofs

open _root_.SSA Ref Nom SepAlg AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} (I : Model N S W) {Γ : Ctx S} {l : S.LTy} {r s : Reg S Γ l}

theorem same {t u : I.T (I.lab l)} (w : W) (ht : Leaf t) (hu : Leaf u)
    (h : I.M.out t w = I.M.out u w) : t = u := by
  rcases ht with rfl | ⟨x, rfl⟩ <;> rcases hu with rfl | ⟨y, rfl⟩
  · rfl
  · rw [Machine.out_bot, Machine.out_ret] at h
    cases Set.singleton_injective (Option.some.inj h)
  · rw [Machine.out_ret, Machine.out_bot] at h
    cases Set.singleton_injective (Option.some.inj h)
  · rw [Machine.out_ret, Machine.out_ret] at h
    have he := Option.some.inj (Set.singleton_injective (Option.some.inj h))
    exact congrArg Tree.ret (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty he).1).1

theorem forced {L : LTyR (faulting I) Γ l} {P : Assn (faulting I) Γ}
    (hr : unitActions r) (hs : unitActions s)
    (h : EqReg L (realize (faulting I) r) (realize (faulting I) s) P)
    (γ : I.env Γ) (hp : (P.sat γ).Nonempty) :
    Leaf ((realize I r).den γ) ∧ (realize I r).den γ = (realize I s).den γ := by
  obtain ⟨w, hw⟩ := hp
  have nf {t : Reg S Γ l} (ht : TypReg L (realize (faulting I) t) P) :
      ¬ (faulting I).M.Faults ((realize I t).den γ) w := by
    rw [← tree_eq I t γ]
    exact (ht γ w hw emp w (join_emp w)).1
  obtain ⟨ht, hu, agree⟩ := eqReg_iff.mp h
  have a := leaf I hr (nf ht)
  have b := leaf I hs (nf hu)
  have eq := agree γ w hw emp w (join_emp w)
  rw [tree_eq, tree_eq] at eq
  exact ⟨a, same (faulting I) w a b eq⟩

private theorem unrestricted (γ : I.env Γ) (y : I.lab l) (w : W) :
    w ∈ (Pointers.unrestricted I Γ l).at γ y := by
  induction l with
  | top => exact y.elim
  | arr => trivial
  | prod l k ih jh =>
    cases y with
    | inl a => exact ih a
    | inr b => exact jh b

private theorem safe {t : Reg S Γ l} (h : ∀ γ, Leaf ((realize I t).den γ)) :
    TypReg (Pointers.unrestricted I Γ l) (realize I t) .top := by
  intro γ
  rcases h γ with b | ⟨x, e⟩
  · rw [b]
    exact fun _ _ _ _ _ => ⟨I.M.not_faults_bot, fun _ _ _ ex => (I.M.not_exits_bot ex).elim⟩
  · rw [e]
    exact Machine.Triple.ret (LTyR.supports_post _ _) (fun w _ => unrestricted I γ x w)

theorem valid_iff (hr : unitActions r) (hs : unitActions s) :
    (∀ i, (language S).Valid i () r s ()) ↔
    ∀ (i : Interpretation S) (γ : i.model.env Γ),
      Leaf ((realize i.model r).den γ) ∧ (realize i.model r).den γ = (realize i.model s).den γ := by
  constructor
  · intro h i γ
    exact forced i.model hr hs (h ⟨i.Names, i.State, faulting i.model⟩) γ ⟨emp, trivial⟩
  · intro h i
    change EqReg (Pointers.unrestricted i.model Γ l) (realize i.model r) (realize i.model s) .top
    apply eqReg_iff.mpr
    have a γ := (h i γ).1
    have b γ := (h i γ).2
    exact ⟨safe i.model a, safe i.model (fun γ => (b γ) ▸ a γ),
      fun γ _ _ _ w _ => congrArg (fun t => i.model.M.out t w) (b γ)⟩

end Silmaril.SSA.AssertionFlowcharts.Partial.Proofs
