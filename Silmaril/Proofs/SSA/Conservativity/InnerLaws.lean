module

public import Silmaril.Proofs.SSA.Conservativity.Selection

/-! All the inner law schemas, including the three laws for read-only code. -/

@[expose] public section
namespace SSA.Conservativity.Counter

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {o : (f : S.EOp) → I.ty (S.etrg f)}

variable [Subsingleton W] [Subsingleton (I.base I.loc)]

theorem laws {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r s : CTm T Γ l .reg}
    {Ty : CJudg T 𝓔 → Prop} {b : Bool} {ε : 𝓔.E Γ}
    (noAx : ∀ {Γ l} (L : LTyR T.parts Γ l) r s P, ¬ Ax L r s P)
    (h : CLaw 𝓔 Ax Ty b L r s P) (ht : ∀ j, Ty j → Holds o j)
    (hr : Holds o (𝓔 := 𝓔) (.reg .part L r P ε)) :
    Holds o (𝓔 := 𝓔) (.eqReg b L r s P) := by
  intro hb γ w hw
  subst b
  have valid := hr γ w hw
  refine valid.equal ?_
  cases h with
  | ax h => exact (noAx _ _ _ _ h).elim
  | observe v _ hf hp =>
    have ha := (lifted (hp γ hw)).1
    simp only [test, test_one]
    rw [select_fun (a := I.val v γ) ha (hf γ), ret_then]
  | exhaleWeaken v _ hp hd =>
    have ha := (lifted hw).1
    have he := hp (γ, I.val v γ) ha
    simp only [test]
    rw [select_fun he (hd γ).functional, select_one (a := I.val v γ) ha
      (fun _ h => (hd γ).functional (join_emp emp) (join_emp emp) (hp _ h) he)]
  | newDiscard => simp only [test]; rw [test_wk]
  | inhaleInhale | exhaleExhale =>
    simp only [test, select_lift, test_swap_env]
    first | apply select_comm _ _ _ true | apply select_comm _ _ _ false
  | newCommOp => simp only [test]; rw [test_swap]
  | newCommInhale | newCommExhale | newCommObserve =>
    simp only [test]
    rw [select_lift]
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
  | havocAbsorb =>
    rw [havoc] at valid ⊢
    split at valid
    next h => rw [ite_eq_left h]
    next => exact valid.elim
  | @discard _ _ _ _ _ _ _ c _ _ h ro =>
    have hv := ht _ h γ w hw
    simp only [test, test_wk]
    cases e : test o c γ () <;> rw [e] at hv
    case loop => exact (hv trivial).elim
    case mark => exact (hv ro).elim
    case fault => exact hv.elim
    case out => rw [(hv.2 ro).1]; exact add_false _
  | @duplicate _ _ _ _ _ _ _ c _ _ h ro =>
    have hv := ht _ h γ w hw
    simp only [test, test_wk, test_one, Model.val]
    cases e : test o c γ () <;> rw [e] at hv
    case out => rw [(hv.2 ro).1]; simp only [thenDo, add_false]; rfl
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
      all_goals first | rfl | (rw [(v.2 ro).1, (v'.2 ro').1]; simp [thenDo])

end SSA.Conservativity.Counter
