module

public import Silmaril.Proofs.SSA.CASChoiceTyping.Tokens

public section
namespace SSA.CASChoiceTyping.Proofs
open Nom SepAlg CASChoice Designated.RAV.Atomic RAV.Atomic
open Designated.Ref (CTm CAx CAssn OpSpec FmlIn obsAny handle subst_sat Interpretation)
open RunOrder.Ref (CDerOn)
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : Ref.CRuleD16.NoRoInv _))

/-- The two children have different variable indices but the same CAS contract. -/
theorem child_der {Γ : Ctx P.sig} {ξ : Comp Γ} (Ax : CAx P.threads)
    (Q : FmlIn P.threads Γ) (v : Tm P.sig .pure ξ.ctx (P.sig.esrc (.inr .cas)))
    (k : P.interp.env Γ → A) (n : ℕ)
    (hQ : ∀ γ, Q.at γ = .tok (1/2) (k γ) .counter)
    (hv : ∀ γ, P.interp.val v.lg γ = (k γ, Val.num 0, Val.num n)) :
    CDerOn (specs P) (effects P) Ax (fun _ => Ref.CRuleD16.NoRoInv)
      (.reg .part (.arr .unit ((obsAny P.threads (.unit :: Γ)).star Q.wk.assn) Fx.one)
        (.op (.inr .cas) v (.app .stoup .unit))
        (((Designated.Ref.obsA P.threads Γ Q.lv ∅).star Q.assn).and .top)
        (Fx.both Fx.nbOnly Fx.one)) := by
  let O := Designated.Ref.obsA P.threads Γ Q.lv ∅
  let a : ((specs P).sp (.inr .cas)).AnnIn Γ := ⟨fun _ => ⟨1/2, .counter⟩, fun _ _ => rfl⟩
  have sat (γ : P.interp.env Γ) :
      Q.assn.sat γ = atE (iThr A) (1/2) (k γ) .counter := by
    change liftP (isemW (Q.at γ)) = _
    rw [hQ]
    exact tok_assn _ _ _
  refine CDerOn.conseq ok .part (CDerOn.op (Sg := specs P) (𝓔 := effects P)
    (F := O) (F' := O.wk) (ε := Fx.one) ok .part a v .unit (fun _ => trivial) ?_ ?_) ?_
  · rintro ⟨γ, x⟩ q ⟨s, t, hs, ht, hj⟩
    refine ⟨t, s, ?_, hs, join_comm hj⟩
    cases x with
    | inl y => exact ht
    | inr u =>
      change t ∈ famE (iThr A) Counting.iapp .counter (P.interp.val v.lg γ).2.1 at ht
      change t ∈ famE (iThr A) Counting.iapp .counter (P.interp.val v.lg γ).2.2
      rw [hv] at ht ⊢
      exact ht
  · refine CDerOn.conseq ok .part (CDerOn.app (ξ := ξ.c) ok .part
      (CDerOn.stoup ok .part) .unit (Fx.le_refl _)) ?_
    rintro γ q ⟨s, t, ⟨hs, -⟩, ht, hj⟩
    refine (congrArg (q ∈ ·) (subst_sat (T := P.threads) _ _ γ)).mpr ?_
    refine ⟨t, s, ⟨ht.1, ?_⟩, ?_, join_comm hj⟩
    · rw [ht.2]; exact Obs.noConfusion
    · change s ∈ atE (iThr A) (1/2) (P.interp.val v.lg γ.1).1 .counter at hs
      change s ∈ Q.assn.sat γ.1
      rw [sat]
      rw [hv] at hs
      exact hs
  · rintro γ q ⟨⟨s, t, hs, ht, hj⟩, -⟩
    refine ⟨t, s, ?_, hs, join_comm hj⟩
    change t ∈ atE (iThr A) (1/2) (P.interp.val v.lg γ).1 .counter
    rw [hv, ← sat]
    exact ht

end
end SSA.CASChoiceTyping.Proofs
