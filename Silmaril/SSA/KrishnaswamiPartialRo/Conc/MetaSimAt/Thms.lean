module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaSimAt.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.MetaSimAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {𝒪 : OpSpecs T} {Ax : CAx T}

/-- Replace expressions using equality on the states allowed by the frame. -/
theorem CDerOn.simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.SimAtOK 𝒪 Ax R j :=
  CDerOn.proof_simAtOK hs hn hE hE' h

variable {Γ : Ctx S} {ξ : Comp Γ} {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
  (hn : R false .narrowReg)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hs hn hE hE'

theorem CDerOn.simAt {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {ξ' : Comp Γ}
    {r : CTm T Γ ξ l .reg} {r' : CTm T Γ ξ' l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε))
    (hr : r.SimAt (fun γ : I.env Γ => (P.sat γ).Nonempty) r') :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L r' P ε) := by
  have h₁ := h.simAtOK hs hn hE hE' (Assn.emp.and P.ceil) _ r' (hr.mono fun _ ⟨_, _, hne⟩ => hne)
  rw [CAssn.star_emp_ceil_self] at h₁
  exact .narrowReg hn μ h₁ (SubD.star_emp_ceil P L)

theorem CDerOn.simAt_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {ξ' : Comp Γ} {t : CTm T Γ ξ l (.lab k)} {t' : CTm T Γ ξ' l (.lab k)}
    {M : LTyR T.parts Γ k} (F : CAssn T Γ) (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M))
    (ht : t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t') :
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.star F) t' (M.star F)) :=
  h.simAtOK hs hn hE hE' F _ t' ht

theorem CDerOn.ghost_reg {μ : Mode} {l : S.LTy} {A : S.Ty} {L : LTyR T.parts (A :: Γ) l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)} {ε : 𝓔.E (A :: Γ)}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.wk (A := A)) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L r.wkG P ε) :=
  h.simAt hs hn hE hE' (CTm.simAt_wk_wkG r _)

theorem CDerOn.ghost_lab {μ : Mode} {l k : S.LTy} {A : S.Ty} {L : LTyR T.parts (A :: Γ) l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (t.wk (A := A)) M)) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L t.wkG M) := by
  have h₁ := h.simAt_lab hs hn hE hE' Assn.emp (CTm.simAt_wk_wkG t _)
  rwa [LTyR.star_emp, LTyR.star_emp] at h₁

theorem CDerOn.rewrite_typing_at {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
    (r : CTm T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.simAt hs hn hE hE' (CTm.simAt_subst₁ r hv)

theorem CDerOn.rewrite_typing_lab_at {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
    (t : CTm T (A :: Γ) ξ.c l (.lab k)) {v w : Tm S .pure ξ.ctx A}
    {M : LTyR T.parts Γ k} (F : CAssn T Γ)
    (hv : ∀ γ, (F.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.star F) (t.subst₁ w) (M.star F)) :=
  h.simAt_lab hs hn hE hE' F (CTm.simAt_subst₁ t hv)

theorem CDerOn.rewrite_left {b : Bool} (hc : R b .rewrite) {l : S.LTy} {L : LTyR T.parts Γ l}
    {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (r.subst₁ v) (r.subst₁ w) P) :=
  .rewrite hc r hv h (h.rewrite_typing_at hs hn hE hE' r hv)

end Ref

end SSA.V60339516
