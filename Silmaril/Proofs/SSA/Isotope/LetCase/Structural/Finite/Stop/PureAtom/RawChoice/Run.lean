module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run.Defs

/-! # Whole-run agreement of the raw choice primitive with the choice model -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Event term)
open Silmaril.Isotope.Semantics (encodeValue BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}

set_option backward.isDefEq.respectTransparency false

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem agree_snoc {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {env : Env (RAtom α Φ)}
    {ρ : BoundEnv (CVal α Φ) β} (h : Agree env ρ) (v : CVal α Φ A) :
    Agree (β := β.snoc A) (extend env (encodeValue _ A v)) (ρ.snoc v) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i

/-- **Whole runs, in continuation-passing form.** At encoded environments,
the erased term bound to any raw continuation that agrees with a typed one
on encoded typed results has the histories of the choice-model run bound to
the typed continuation. -/
theorem run_cps_proof (htot : ChoiceTotal pe ch) : {n : Nat} → {β : BoundCtx (Ty α) n} → {t : Tm Empty Φ n} →
    {A : Ty α} → (d : Derivation Φ Γ₀ β t A) → (env : Env (RAtom α Φ)) → (ρ : BoundEnv (CVal α Φ) β) →
    Agree env ρ → {B : Ty α} → (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) → RT) →
    (g : CVal α Φ A → CObs α Φ (CVal α Φ B)) → (∀ v, obs B (k (encodeValue _ A v)) = (g v).outcomes) →
    obs B ((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase t) >>= k : RT)) =
      (mrun (choiceModel pe ch) d ρ >>= g).outcomes
  | _, _, _, _, .fv (x := x) _, _, _, _, _, _, _, _ => nomatch x
  | _, _, _, _, .bv (ι := i), env, ρ, h, _, k, g, hk => by
    change obs _ (((pure (env i.val) : RT) >>= k : RT)) = (pure (ρ i) >>= g).outcomes
    rw [pure_bind, pure_bind, h i]
    exact hk _
  | _, _, _, _, .op (f := f) ha, env, ρ, h, _, k, g, hk => by
    change obs _ (((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase _) >>= choicePrimitive pe ch f : RT) >>= k : RT)) =
      ((mrun (choiceModel pe ch) ha ρ >>= (choiceModel pe ch).eval f) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine run_cps_proof htot ha env ρ h _ _ (fun a => ?_)
    by_cases hf : IsPure pe f
    · exact obs_prim_pure_bind_proof htot hf a k g hk
    · exact obs_prim_effectful_bind_proof hf a k g hk
  | _, _, _, _, .let₁ ha hb, env, ρ, h, _, k, g, hk => by
    change obs _ (((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase _) >>= fun v =>
        term (choicePrimitive pe ch) (extend env v) (Morphism.CaseSSA.erase _) : RT) >>= k : RT)) =
      ((mrun (choiceModel pe ch) ha ρ >>= fun a => mrun (choiceModel pe ch) hb (ρ.snoc a)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    exact run_cps_proof htot ha env ρ h _ _ (fun a => run_cps_proof htot hb _ _ (agree_snoc h a) k g hk)
  | _, _, _, _, .unit, env, ρ, h, _, k, g, hk => by
    change obs _ (((pure .unit : RT) >>= k : RT)) = (pure PUnit.unit >>= g).outcomes
    rw [pure_bind, pure_bind]
    exact hk _
  | _, _, _, _, .pair ha hb, env, ρ, h, _, k, g, hk => by
    change obs _ (((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase _) >>= fun x =>
        term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase _) >>= fun y => pure (.pair x y) : RT) >>= k : RT)) =
      ((mrun (choiceModel pe ch) ha ρ >>= fun a => mrun (choiceModel pe ch) hb ρ >>= fun b => pure (a, b)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine run_cps_proof htot ha env ρ h _ _ (fun a => ?_)
    simp only [bind_assoc, pure_bind]
    exact run_cps_proof htot hb env ρ h _ _ (fun b => hk (a, b))
  | _, _, _, _, .let₂ ha hc, env, ρ, h, _, k, g, hk => by
    simp only [Morphism.CaseSSA.erase, term, mrun, LocallyNameless.Derivation.denote, bind_assoc]
    exact run_cps_proof htot ha env ρ h _ _ (fun ab =>
      run_cps_proof htot hc _ _ (agree_snoc (agree_snoc h ab.1) ab.2) k g hk)
  | _, _, _, _, .inl ha, env, ρ, h, _, k, g, hk => by
    change obs _ (((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase _) >>= fun v => pure (.inl v) : RT) >>= k : RT)) =
      ((mrun (choiceModel pe ch) ha ρ >>= fun a => pure (Sum.inl a)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine run_cps_proof htot ha env ρ h _ _ (fun a => ?_)
    simp only [pure_bind]
    exact hk (Sum.inl a)
  | _, _, _, _, .inr hb, env, ρ, h, _, k, g, hk => by
    change obs _ (((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase _) >>= fun v => pure (.inr v) : RT) >>= k : RT)) =
      ((mrun (choiceModel pe ch) hb ρ >>= fun b => pure (Sum.inr b)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine run_cps_proof htot hb env ρ h _ _ (fun b => ?_)
    simp only [pure_bind]
    exact hk (Sum.inr b)
  | _, _, _, _, .case he hl hr, env, ρ, h, _, k, g, hk => by
    simp only [Morphism.CaseSSA.erase, term, mrun, LocallyNameless.Derivation.denote, bind_assoc]
    refine run_cps_proof htot he env ρ h _ _ (fun e => ?_)
    rcases e with a | b
    · exact run_cps_proof htot hl _ _ (agree_snoc h a) k g hk
    · exact run_cps_proof htot hr _ _ (agree_snoc h b) k g hk
  | _, _, _, _, .abort ha, env, ρ, h, _, k, g, hk => by
    change obs _ (((term (choicePrimitive pe ch) env (Morphism.CaseSSA.erase _) >>= fun _ =>
        Silmaril.Elgot.ITree.diverge : RT) >>= k : RT)) =
      ((mrun (choiceModel pe ch) ha ρ >>= fun z => PEmpty.elim z) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    exact run_cps_proof htot ha env ρ h _ _ (fun z => z.elim)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem agree_encEnv {n : Nat} {β : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Φ) β) : Agree (encEnv ρ) ρ :=
  fun i => by simp [encEnv, i.isLt]

/-- **Whole runs.** The erased term's typed histories are the choice-model
run's outcomes. -/
theorem run_obs_proof (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : BoundEnv (CVal α Φ) β) :
    obs A (term (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseSSA.erase t)) = (mrun (choiceModel pe ch) d ρ).outcomes := by
  have h := run_cps_proof htot d (encEnv ρ) ρ (agree_encEnv ρ) pure pure (fun v => by
    ext o
    change TObs _ _ o ↔ _
    rw [obs_pure_iff_proof]
    rfl)
  rwa [bind_pure, bind_pure] at h

/-- **Reflection from raw observations.** Equal typed histories of the
erased terms under every choice-induced raw primitive, at the encodings of
separated environments, are equal choice runs. -/
theorem choiceRuns_of_obs_proof {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β, Separated ρ →
      obs A (term (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseSSA.erase t)) =
        obs A (term (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseSSA.erase u))) :
    ChoiceRuns pe d e := fun ch htot ρ sep =>
  Silmaril.Semantics.NondeterministicTrace.Tagged.outcomes_injective
    ((run_obs_proof htot d ρ).symm.trans ((h ch htot ρ sep).trans (run_obs_proof htot e ρ)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
