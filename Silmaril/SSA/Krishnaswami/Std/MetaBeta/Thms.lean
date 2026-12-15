module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaBeta.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# ⇒-β and `inhale-exhale` at the standard model (notes/concurrent/theorems.md (S7))

An effect of the standard model is its three predicates, so it does not depend on the context,
and every effect is a weakened one; and the order of effects does not depend on the assertion.
So ⇒-β, `inhale-exhale` and `new-inhale-exhale` preserve typing there with no hypothesis on the
effect algebra.

* `Std.eff_wkBound`: the effect algebra of the standard model has `CEffAlg.WkBound`.
* `Std.arr_beta`: **(S7), ⇒-β**, for the derivations without `ro-inv` and `eq-effect`.
* `Std.arrBeta_left`: the rule ⇒-β with the typing of the left side only.
* `Std.eff_leEnv`: the effect algebra of the standard model has `CEffAlg.LeEnv`.
* `Std.inhale_exhale`, `Std.new_inhale_exhale`: **(S7), `inhale-exhale` and `new-inhale-exhale`**.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)} {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- Every effect of the standard model is a weakened one. -/
theorem eff_wkBound : (eff 𝔸).WkBound := fun _ ε => ⟨ε, Fx.le_refl _, Fx.le_refl _⟩

/-- **(S7), ⇒-β at the standard model**: `Γ | k : L ⊢ (λx. r) v : P ! ε`, derived without `ro-inv` and
`eq-effect`, gives `Γ | k : L ⊢ r[v/x] : P ! ε'` for an effect `ε'` with every predicate of `ε`. -/
theorem arr_beta {μ : Mode} {A : sig.Ty} {r : CTm (thr 𝔸) (A :: Γ) l .reg}
    {v : Tm sig .pure Γ A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : (eff 𝔸).E Γ, CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (r.subst₁ v) P ε') ∧
      ((eff 𝔸).fx ε').le ((eff 𝔸).fx ε) :=
  h.arr_beta CRule.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    eff_wkBound

/-- The rule ⇒-β at the standard model, with the typing of the left side only. -/
theorem arrBeta_left {b : Bool} {A : sig.Ty} {r : CTm (thr 𝔸) (A :: Γ) l .reg}
    {v : Tm sig .pure Γ A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P) :=
  h.arrBeta_left CRule.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) eff_wkBound ⟨by decide, by decide, by decide⟩

/-- The order of effects of the standard model does not depend on the assertion. -/
theorem eff_leEnv : (eff 𝔸).LeEnv := fun h _ => h

/-- **(S7), `inhale-exhale` at the standard model**: `Γ | k : L ⊢ inhale x. Q; exhale Q; r : P ! ε`,
derived without `ro-inv` and `eq-effect`, for `Q` available, gives `Γ | k : L ⊢ r : P ! ε`. -/
theorem inhale_exhale {μ : Mode} {A : sig.Ty} {Q : Assn (model 𝔸) (A :: Γ)}
    {r : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ} (hav : Q.Avail)
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv
      (.reg μ L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L r P ε) :=
  h.inhale_exhale eff_leEnv CRule.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) hav

/-- **(S7), `new-inhale-exhale` at the standard model.** -/
theorem new_inhale_exhale {μ : Mode} {A : sig.Ty}
    {Q : Assn (model 𝔸) (A :: .base (model 𝔸).loc :: Γ)} {r : CTm (thr 𝔸) Γ l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ} (hav : Q.AvailNu)
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv
      (.reg μ L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L r P ε) :=
  h.new_inhale_exhale eff_leEnv CRule.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) hav

end Std

end SSA
