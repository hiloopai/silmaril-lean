module

public import Silmaril.SSA.Krishnaswami.Std.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaBeta.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)} {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- Every effect of the standard model is a weakened one. -/
theorem eff_wkBoundRev : (effRev 𝔸).WkBound := fun _ ε => ⟨ε, .inr (Fx.le_refl _), Fx.le_refl _⟩

/-- **(S7), ⇒-β at the standard model**: `Γ | k : L ⊢ (λx. r) v : P ! ε`, derived without `ro-inv` and
`eq-effect`, gives `Γ | k : L ⊢ r[v/x] : P ! ε'` for an effect `ε'` with every predicate of `ε`. -/
theorem arr_betaRev {μ : Mode} {A : sig.Ty} {r : CTm (thr 𝔸) (A :: Γ) l .reg}
    {v : Tm sig .pure Γ A} {P : CAssn (thr 𝔸) Γ} {ε : (effRev 𝔸).E Γ}
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : (effRev 𝔸).E Γ, CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg μ L (r.subst₁ v) P ε') ∧
      ((effRev 𝔸).fx ε').le ((effRev 𝔸).fx ε) :=
  h.arr_beta CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    eff_wkBoundRev

/-- The rule ⇒-β at the standard model, with the typing of the left side only. -/
theorem arrBeta_leftRev {b : Bool} {A : sig.Ty} {r : CTm (thr 𝔸) (A :: Γ) l .reg}
    {v : Tm sig .pure Γ A} {P : CAssn (thr 𝔸) Γ} {ε : (effRev 𝔸).E Γ}
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P) :=
  h.arrBeta_left CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) eff_wkBoundRev ⟨by decide, by decide, by decide⟩

/-- The order of effects of the standard model depends on the assertion only through the
environments at which it has a state: through whether it entails `⊥`. -/
theorem eff_leEnvRev : (effRev 𝔸).LeEnv := fun h hne =>
  h.imp (fun hP γ _ hw => (hne γ ⟨_, hw⟩).elim fun _ hw' => (hP γ hw').elim) id

/-- **(S7), `inhale-exhale` at the standard model**: `Γ | k : L ⊢ inhale x. Q; exhale Q; r : P ! ε`,
derived without `ro-inv` and `eq-effect`, for `Q` available, gives `Γ | k : L ⊢ r : P ! ε`. -/
theorem inhale_exhaleRev {μ : Mode} {A : sig.Ty} {Q : Assn (model 𝔸) (A :: Γ)}
    {r : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (effRev 𝔸).E Γ} (hav : Q.Avail)
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv
      (.reg μ L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P ε)) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg μ L r P ε) :=
  h.inhale_exhale eff_leEnvRev CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) hav

/-- **(S7), `new-inhale-exhale` at the standard model.** -/
theorem new_inhale_exhaleRev {μ : Mode} {A : sig.Ty}
    {Q : Assn (model 𝔸) (A :: .base (model 𝔸).loc :: Γ)} {r : CTm (thr 𝔸) Γ l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε : (effRev 𝔸).E Γ} (hav : Q.AvailNu)
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv
      (.reg μ L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) P ε)) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg μ L r P ε) :=
  h.new_inhale_exhale eff_leEnvRev CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) hav

end Std

end SSA
