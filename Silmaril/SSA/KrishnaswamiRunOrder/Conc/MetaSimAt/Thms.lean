module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaSimAt.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.MetaSimAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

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

variable {Sg : OpSpecs T} {Ax : CAx T}

/-- The theorem, in the form of the induction. -/
theorem CDerOn.simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : CJudg.SimAtOK Sg Ax R j :=
  CDerOn.proof_simAtOK hs hn hE hE' h

variable {Γ : Ctx S} {ξ : Comp Γ} {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
  (hn : R false .narrowReg)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hs hn hE hE'

/-- **A typing of a region at `P` is a typing of every region that is the same where `P` has a
state**: the same but for values and annotations equal at the environments at which `P` holds of
some state.  For rules that have `narrow`, `sub-effect` and no rule `eq-effect`. -/
theorem CDerOn.simAt {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {ξ' : Comp Γ}
    {r : CTm T Γ ξ l .reg} {r' : CTm T Γ ξ' l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε))
    (hr : r.SimAt (fun γ : I.env Γ => (P.sat γ).Nonempty) r') :
    CDerOn Sg 𝓔 Ax R (.reg μ L r' P ε) := by
  have h₁ := h.simAtOK hs hn hE hE' (Assn.emp.and P.ceil) _ r' (hr.mono fun _ ⟨_, _, hne⟩ => hne)
  rw [CAssn.star_emp_ceil_self] at h₁
  exact .narrowReg hn μ h₁ (SubD.star_emp_ceil P L)

/-- The same for a label term, which has no precondition: beside a frame, for a term that is the
same where the frame has a state. -/
theorem CDerOn.simAt_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {ξ' : Comp Γ} {t : CTm T Γ ξ l (.lab k)} {t' : CTm T Γ ξ' l (.lab k)}
    {M : LTyR T.parts Γ k} (F : CAssn T Γ) (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (ht : t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t') :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F)) :=
  h.simAtOK hs hn hE hE' F _ t' ht

/-- **The marking of a variable that a region does not have** (notes/concurrent/theorems.md
(S3′)): the typing of a region weakened by a computational variable is a typing of the region
weakened by a ghost variable.  So the rule `∃`, whose variable is a ghost variable, applies to a
variable that a former of the program binds, when the region does not have it.

No proof uses this statement yet: `arr-η` (`Generic/Calculus/Conc/MetaEta.lean`) uses the one for a
label term, `CDerOn.ghost_lab`, and `sum-η` uses `CDerOn.simAt` directly. -/
theorem CDerOn.ghost_reg {μ : Mode} {l : S.LTy} {A : S.Ty} {L : LTyR T.parts (A :: Γ) l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)} {ε : 𝓔.E (A :: Γ)}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (r.wk (A := A)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L r.wkG P ε) :=
  h.simAt hs hn hE hE' (CTm.simAt_wk_wkG r _)

/-- The same for a label term. -/
theorem CDerOn.ghost_lab {μ : Mode} {l k : S.LTy} {A : S.Ty} {L : LTyR T.parts (A :: Γ) l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (t.wk (A := A)) M)) :
    CDerOn Sg 𝓔 Ax R (.lab μ L t.wkG M) := by
  have h₁ := h.simAt_lab hs hn hE hE' Assn.emp (CTm.simAt_wk_wkG t _)
  rwa [LTyR.star_emp, LTyR.star_emp] at h₁

/-- **`rewrite` for typing** (notes/concurrent/theorems.md (S7)): if `v = w` at the environments
at which `P` holds of some state, then `r[v/z] : P ! ε` gives `r[w/z] : P ! ε`. -/
theorem CDerOn.rewrite_typing_at {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
    (r : CTm T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.simAt hs hn hE hE' (CTm.simAt_subst₁ r hv)

/-- `rewrite` for the typing of a label term, beside a frame: for two values equal where the frame
has a state. -/
theorem CDerOn.rewrite_typing_lab_at {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
    (t : CTm T (A :: Γ) ξ.c l (.lab k)) {v w : Tm S .pure ξ.ctx A}
    {M : LTyR T.parts Γ k} (F : CAssn T Γ)
    (hv : ∀ γ, (F.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) (t.subst₁ w) (M.star F)) :=
  h.simAt_lab hs hn hE hE' F (CTm.simAt_subst₁ t hv)

/-- **The rule `rewrite` with the typing of one side**: the typing of the other side is
derivable. -/
theorem CDerOn.rewrite_left {b : Bool} (hc : R b .rewrite) {l : S.LTy} {L : LTyR T.parts Γ l}
    {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (r.subst₁ v) (r.subst₁ w) P) :=
  .rewrite hc r hv h (h.rewrite_typing_at hs hn hE hE' r hv)

end Ref

end SSA.RunOrder
