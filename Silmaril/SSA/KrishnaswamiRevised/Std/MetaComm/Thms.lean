module

public import Silmaril.SSA.Krishnaswami.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaCommExhale.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaComm.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)} {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- **(S7), ⇒-η from left to right, at the standard model.** -/
theorem arr_eta {μ : Mode} {A : sig.Ty} {t : CTm (thr 𝔸) Γ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.lab μ L t (.arr A P φ)) :=
  h.arr_eta CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    CRuleRev.noRoInv_of_isLabFormer

/-- **(S7), ⇒-η from right to left, at the standard model.** -/
theorem arr_eta_invRev {μ : Mode} {A : sig.Ty} {t : CTm (thr 𝔸) Γ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.lab μ L t (.arr A P φ))) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  h.arr_eta_inv CRuleRev.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (φ : Fx)
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩

/-- **(S7), `exhale-exhale` at the standard model**, from left to right. -/
theorem exhale_exhaleRev {μ : Mode} {A B : sig.Ty} {Q₁ : Assn (model 𝔸) (A :: Γ)}
    {Q₂ : Assn (model 𝔸) (B :: Γ)} {r : CTm (thr 𝔸) (B :: A :: Γ) l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε : (effRev 𝔸).E Γ}
    (hd₁ : ∀ γ, (Q₁.fam γ).Determinate) (hd₂ : ∀ γ, (Q₂.fam γ).Determinate)
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv
      (.reg μ L (.exhale A Q₁ (.exhale B (Q₂.ren Ren.wk.lift) r)) P ε)) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv
      (.reg μ L (.exhale B Q₂ (.exhale A (Q₁.ren Ren.wk.lift) (r.ren Ren.swap))) P
        ((effRev 𝔸).seq (effRev 𝔸).exhale ((effRev 𝔸).seq (effRev 𝔸).exhale ε))) :=
  h.exhale_exhale eff_leEnvRev CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩ hd₁ hd₂

/-- **(S7), `new-commute` over `exhale` at the standard model**, from left to right. -/
theorem new_comm_exhaleRev {μ : Mode} {A : sig.Ty} {Q : Assn (model 𝔸) (A :: Γ)}
    {r : CTm (thr 𝔸) (A :: .base (model 𝔸).loc :: Γ) l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (effRev 𝔸).E Γ} (hd : ∀ γ, (Q.fam γ).Determinate)
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv
      (.reg μ L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P
      ((effRev 𝔸).seq (effRev 𝔸).exhale ((effRev 𝔸).seq (effRev 𝔸).new ε))) :=
  h.new_comm_exhale eff_leEnvRev CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hd

end Std

end SSA
