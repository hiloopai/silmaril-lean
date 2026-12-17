module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaThen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaThen

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaThen.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CJudg.ThenOK.der {R : Bool → CRule → Prop} {j : CJudg T 𝓔} (h : CJudg.ThenOK 𝒪 Ax R j) :
    CDerOn 𝒪 𝓔 Ax R j :=
  CJudg.ThenOK.proof_der h

local macro "ok " h:ident : term =>
  `((Or.inl ⟨$h, by decide, by decide⟩ : CRule.NoThen _ _ _))

local macro "se" : term => `((Or.inr (Or.inl ⟨rfl, rfl⟩) : CRule.NoThen _ false CRule.subEffectReg))

theorem CDerOn.thenOK {R : Bool → CRule → Prop} {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.ThenOK 𝒪 Ax (CRule.NoThen R) j :=
  CDerOn.proof_thenOK h

section Statements

variable {R : Bool → CRule → Prop}

theorem CDerOn.then_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (δ : 𝓔.E Γ) :
    CDerOn 𝒪 𝓔 Ax (CRule.NoThen R) (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ)) :=
  h.thenOK.2 δ

theorem CDerOn.then_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M))
    (δ : 𝓔.E Γ) :
    CDerOn 𝒪 𝓔 Ax (CRule.NoThen R) (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ))) :=
  h.thenOK.2 δ

theorem CDerOn.noThen {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax (CRule.NoThen R) j :=
  CDerOn.proof_noThen h

theorem cDer_iff_noThen {j : CJudg T 𝓔} :
    CDer 𝒪 𝓔 Ax j ↔ CDerOn 𝒪 𝓔 Ax (fun _ c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  proof_cDer_iff_noThen

theorem CRule.NoThen.noRoInv (hR : CRule.NoRo R) (c : CRule)
    (hc : CRule.NoThen R false c) :
    c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧ c ≠ .roInvTot := by
  rcases hc with hc | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
  · exact ⟨hc.2.1, hc.2.2, fun e => hR.1 (e ▸ hc.1), fun e => hR.2 (e ▸ hc.1)⟩
  all_goals exact ⟨by decide, by decide, by decide, by decide⟩

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l₀ (.lab l)}

section On

variable {R' : Bool → CRule → Prop} (H : StoupRules 𝒪 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub in
theorem StoupRules.noThen_sub : ∀ b c, CRule.NoThen R b c → R' b c :=
  StoupRules.proof_noThen_sub H hsub

variable (hR : CRule.NoRo R)

include H hsub hR

theorem CDerOn.ssubstOn_reg_of_noRoInv {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn 𝒪 𝓔 Ax R' (.lab μ' L t M)) : CDerOn 𝒪 𝓔 Ax R' (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubstOn_reg H (H.noThen_sub hsub) (CRule.NoThen.noRoInv hR) hμ ht

theorem CDerOn.ssubstOn_lab_of_noRoInv {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn 𝒪 𝓔 Ax R' (.lab μ' L t M)) : CDerOn 𝒪 𝓔 Ax R' (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubstOn_lab H (H.noThen_sub hsub) (CRule.NoThen.noRoInv hR) hμ ht

end On

variable (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (hR : CRule.NoRo R)

include hlaw hR

theorem CDerOn.ssubst_reg_of_noRoInv {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t M)) : CDer 𝒪 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubst_reg hlaw (CRule.NoThen.noRoInv hR) hμ ht

theorem CDerOn.ssubst_lab_of_noRoInv {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t M)) : CDer 𝒪 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubst_lab hlaw (CRule.NoThen.noRoInv hR) hμ ht

theorem CDerOn.ssubst_eqReg_of_noRoInv {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (ht : CDer 𝒪 𝓔 Ax (.lab .part L t M)) (ht' : CDer 𝒪 𝓔 Ax (.lab .part L t' M))
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg .part M r P ε)) (hr' : CDerOn 𝒪 𝓔 Ax R (.reg .part M r' P ε'))
    (et : CDer 𝒪 𝓔 Ax (.eqLab b L t t' M)) (er : CDer 𝒪 𝓔 Ax (.eqReg b M r r' P)) :
    CDer 𝒪 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn.ssubst_eqReg hlaw (CRule.NoThen.noRoInv hR) ht ht' hr.noThen hr'.noThen et er

theorem CDerOn.ssubst_eqLab_of_noRoInv {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)}
    {s s' : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (ht : CDer 𝒪 𝓔 Ax (.lab .part L t M)) (ht' : CDer 𝒪 𝓔 Ax (.lab .part L t' M))
    (hs : CDerOn 𝒪 𝓔 Ax R (.lab .part M s K)) (hs' : CDerOn 𝒪 𝓔 Ax R (.lab .part M s' K))
    (et : CDer 𝒪 𝓔 Ax (.eqLab b L t t' M)) (es : CDer 𝒪 𝓔 Ax (.eqLab b M s s' K)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.ssubst_eqLab hlaw (CRule.NoThen.noRoInv hR) ht ht' hs.noThen hs'.noThen et es

end Statements

end Ref

end SSA.V029ee33c
