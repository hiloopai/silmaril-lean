module

public import Silmaril.Proofs.SSA.RestrictiveExits.Selection

/-! All the inner law schemas, including the three laws for read-only code. -/

@[expose] public section
namespace SSA.RestrictiveTest

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {o : Oracle I}

variable [Peak 𝔸 W] [Subsingleton (I.base I.loc)]

omit [Peak 𝔸 W] [Subsingleton (I.base I.loc)] in
private theorem remove_cases {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    remove P γ = mark ∨ remove P γ = fault ∨ ∃ x, remove P γ = ret x := by
  unfold remove select pick missing
  split
  · exact .inr (.inr ⟨_, rfl⟩)
  · split <;> first | exact .inl rfl | exact .inr (.inl rfl)

theorem laws {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r s : CTm T Γ l .reg}
    {Ty : CJudg T 𝓔 → Prop} {b : Bool} {ε ε' : 𝓔.E Γ}
    (noAx : ∀ {Γ l} (L : LTyR T.parts Γ l) r s P, ¬ Ax L r s P)
    (h : CLaw 𝓔 Ax Ty b L r s P) (ht : ∀ j, Ty j → Holds o j)
    (hr : Holds o (𝓔 := 𝓔) (.reg .part L r P ε))
    (hs : Holds o (𝓔 := 𝓔) (.reg .part L s P ε')) :
    Holds o (𝓔 := 𝓔) (.eqReg b L r s P) := by
  intro hb γ w hw
  have valid := hr γ w hw
  have right := hs γ w hw
  refine valid.equal ?_
  cases h with
  | ax h => exact (noAx _ _ _ _ h).elim
  | observe v _ hf hp =>
    obtain ⟨q, ha, _⟩ := lifted (hp γ hw)
    simp only [test, test_one]
    rw [witness_fun (a := I.val v γ) ha (hf γ), ret_then]
  | @exhaleWeaken _ _ _ _ _ P _ _ v _ hp hd =>
    obtain ⟨q, ha, _⟩ := lifted hw
    have he := hp (γ, I.val v γ) ha
    have hd' : (P.fam γ).Determinate := by
      intro _ _ _ _ _ _ _ j k a b
      exact hd γ j k (hp _ a) (hp _ b)
    simp only [test]
    by_cases h : q = emp
    · subst q
      rw [remove_emp he (hd γ), remove_emp (a := I.val v γ) ha hd']
    · rw [remove_nonempty he h (hd γ), remove_nonempty (a := I.val v γ) ha h hd']
  | newDiscard => simp only [test]; rw [test_wk]
  | inhaleInhale =>
    simp only [test, select_lift, test_swap_env]
    apply select_comm _ _ _ true
  | @exhaleExhale _ _ _ _ _ _ P Q _ _ _ _ =>
    simp only [test, remove_lift, test_swap_env] at valid right ⊢
    rcases remove_cases P γ with p|p|⟨a,p⟩ <;> rcases remove_cases Q γ with q|q|⟨b,q⟩ <;>
      simp only [p, q, thenDo] at valid right ⊢ <;> first | rfl | exact valid.elim | exact right.elim
  | newCommOp => simp only [test, stuck]; rw [test_swap, stuck_swap]
  | newCommInhale | newCommExhale | newCommObserve =>
    simp only [test]
    first | rw [select_lift] | rw [remove_lift] | rw [witness_lift]
    congr 1
    funext x
    rw [test_swap]
  | newCommNew => simp only [test]; rw [test_swap]
  | inhaleExhale _ h _ => exact matched (available h) _
  | newInhaleExhale _ h _ =>
    change test o (.inhale _ _ _) _ _ = _
    rw [matched (available_new h _), test_wk]
  | newInhale =>
    have h : select (Assn.emp (I := I) (Γ := .base I.loc :: Γ)) γ mark =
        ret (I.ofName (Classical.arbitrary 𝔸)) := by
      apply select_one
      · rfl
      · exact fun x _ => @Subsingleton.elim (I.base I.loc) _ x _
    simp only [test, h, ret_then]
  | havocIdem => simp only [havoc]; split <;> rfl
  | @havocAbsorb _ _ _ _ Q Q' _ _ hp hd =>
    simp only [havoc] at valid ⊢
    by_cases h : emp ∈ Q'.sat γ
    · rw [ite_eq_left h, ite_eq_left (hp γ h)]
    rw [ite_eq_right h] at valid ⊢
    by_cases k : (Q'.sat γ).Nonempty
    · obtain ⟨u, hu⟩ := k
      have no : emp ∉ Q.sat γ := by
        intro he
        have e := (hd γ (a₁ := ()) (a₂ := ()) (join_emp u) (join_comm (join_emp u)) he (hp γ hu)).2
        exact h (e ▸ hu)
      rw [ite_eq_right no, ite_eq_left ⟨u, hu⟩, ite_eq_left ⟨u, hp γ hu⟩]
    · rw [ite_eq_right k] at valid
      exact valid.elim
  | @discard _ _ _ _ _ _ _ c _ _ h ro =>
    have hv := ht _ h γ w hw
    simp only [test, test_wk]
    cases e : test o c γ () <;> rw [e] at hv
    case loop => exact (hv trivial).elim
    case mark => exact (hv ro).elim
    case fault => exact hv.elim
    case out => rw [hv.2.1 trivial]; exact add_false _
  | @duplicate _ _ _ _ _ _ _ c _ _ h ro =>
    have hv := ht _ h γ w hw
    simp only [test, test_wk, test_one, Model.val]
    cases e : test o c γ () <;> rw [e] at hv
    case out => simp only [thenDo, add_add, Bool.or_self]; rfl
    all_goals rfl
  | @commuteRo _ _ _ _ _ _ _ _ _ c d _ _ _ h ro h' ro' =>
    have v := ht _ h γ w hw
    have v' := ht _ h' γ w hw
    simp only [test, test_wk, test_swap_env]
    cases e : test o c γ () <;> rw [e] at v
    case mark => exact (v ro).elim
    case fault => exact v.elim
    all_goals
      cases e' : test o d γ () <;> rw [e'] at v'
      case mark => exact (v' ro').elim
      case fault => exact v'.elim
      all_goals first | rfl | (simp only [thenDo, add_add]; rw [Bool.or_comm])

  | forkJoin P | forkFork P | forkFirst P | forkPast P | newlockDestroy P | acquireRelease P =>
    cases hb with
    | inl h => cases h
    | inr e => exact (e.false (P.at γ)).elim
  | joinJoin | detachFork | detachJoin | detachDetach | detachNewlock | detachAcquire |
    detachRelease | detachDestroy | acquireAcquire => rfl

end SSA.RestrictiveTest
