module

public import Silmaril.SSA.Krishnaswami.Conc.MetaCommExhale.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaEta.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# ⇒-η from right to left and the commutations of `exhale` at the standard model
(notes/concurrent/theorems.md (S7))

An effect of the standard model is its three predicates: every `φ` is the effect of a body, and
the order of effects does not depend on the assertion.

* `Std.arr_eta_inv`: **(S7), ⇒-η from right to left**, for the derivations without `ro-inv` and
  `eq-effect`.
* `Std.exhale_exhale`, `Std.new_comm_exhale`: **(S7), `exhale-exhale` and `new-commute` over
  `exhale`**, from left to right.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)} {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- **(S7), ⇒-η from right to left, at the standard model.** -/
theorem arr_eta_inv {μ : Mode} {A : sig.Ty} {t : CTm (thr 𝔸) Γ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.lab μ L t (.arr A P φ))) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  h.arr_eta_inv CRule.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (φ : Fx)
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩

/-- **(S7), `exhale-exhale` at the standard model**, from left to right. -/
theorem exhale_exhale {μ : Mode} {A B : sig.Ty} {Q₁ : Assn (model 𝔸) (A :: Γ)}
    {Q₂ : Assn (model 𝔸) (B :: Γ)} {r : CTm (thr 𝔸) (B :: A :: Γ) l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hd₁ : ∀ γ, (Q₁.fam γ).Determinate) (hd₂ : ∀ γ, (Q₂.fam γ).Determinate)
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv
      (.reg μ L (.exhale A Q₁ (.exhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv
      (.reg μ L (.exhale B Q₂ (.exhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P
        ((eff 𝔸).seq (eff 𝔸).exhale ((eff 𝔸).seq (eff 𝔸).exhale ε))) :=
  h.exhale_exhale eff_leEnv CRule.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩ hd₁ hd₂

/-- **(S7), `new-commute` over `exhale` at the standard model**, from left to right. -/
theorem new_comm_exhale {μ : Mode} {A : sig.Ty} {Q : Assn (model 𝔸) (A :: Γ)}
    {r : CTm (thr 𝔸) (A :: .base (model 𝔸).loc :: Γ) l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv
      (.reg μ L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P
      ((eff 𝔸).seq (eff 𝔸).exhale ((eff 𝔸).seq (eff 𝔸).new ε))) :=
  h.new_comm_exhale eff_leEnv CRule.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hd

end Std

end SSA
