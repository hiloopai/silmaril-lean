module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSimAt.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaSimAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : Graded.CEffAlg T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The theorem, in the form of the induction. -/
theorem Graded.CDerOn.simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.SimAtOK Sg Ax R :=
  Graded.CDerOn.proof_simAtOK hs hn hE hE' h

variable {Γ : Ctx S} {ξ : Comp Γ} {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
  (hn : R false .narrowReg)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hs hn hE hE'

/-- **A typing of a region at `P` is a typing of every region that is the same where `P` has a
state**: the same but for values and annotations equal at the environments at which `P` holds of
some state.  For rules that have `narrow`, `sub-effect` and no rule `eq-effect`. -/
theorem Graded.CDerOn.simAt {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {ξ' : Comp Γ}
    {r : CTm9BA T Γ ξ l .reg} {r' : CTm9BA T Γ ξ' l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε))
    (hr : r.SimAt (fun γ : I.env Γ => (P.sat γ).Nonempty) r') :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r' P ε) := by
  have h₁ := h.simAtOK hs hn hE hE' (AssnD16.emp.and P.ceil) _ r' (hr.mono fun _ ⟨_, _, hne⟩ => hne)
  rw [CAssnD16.star_emp_ceil_self] at h₁
  exact .narrowReg hn μ h₁ (SubDD16.star_emp_ceil P L)

/-- The same for a label term, which has no precondition: beside a frame, for a term that is the
same where the frame has a state. -/
theorem Graded.CDerOn.simAt_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {ξ' : Comp Γ} {t : CTm9BA T Γ ξ l (.lab k)} {t' : CTm9BA T Γ ξ' l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (F : CAssnD16 T Γ) (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (ht : t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t') :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F)) :=
  h.simAtOK hs hn hE hE' F _ t' ht

/-- **The marking of a variable that a region does not have** (notes/concurrent/theorems.md
(S3′)): the typing of a region weakened by a computational variable is a typing of the region
weakened by a ghost variable.  So the rule `∃`, whose variable is a ghost variable, applies to a
variable that a former of the program binds, when the region does not have it.

No proof uses this statement yet: `arr-η` (`Conc/MetaEta.lean`) uses the one for a label term,
`CDerOn.ghost_lab`, and `sum-η` uses `CDerOn.simAt` directly. -/
theorem Graded.CDerOn.ghost_reg {μ : Mode} {l : S.LTy} {A : S.Ty} {L : LTyRD16 T.parts (A :: Γ) l}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T (A :: Γ)} {ε : 𝓔.E (A :: Γ)}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.wk (A := A)) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r.wkG P ε) :=
  h.simAt hs hn hE hE' (CTm9BA.simAt_wk_wkG r _)

/-- The same for a label term. -/
theorem Graded.CDerOn.ghost_lab {μ : Mode} {l k : S.LTy} {A : S.Ty} {L : LTyRD16 T.parts (A :: Γ) l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L (t.wk (A := A)) M)) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t.wkG M) := by
  have h₁ := h.simAt_lab hs hn hE hE' AssnD16.emp (CTm9BA.simAt_wk_wkG t _)
  rwa [LTyRD16.star_emp, LTyRD16.star_emp] at h₁

/-- **`rewrite` for typing** (notes/concurrent/theorems.md (S7)): if `v = w` at the environments
at which `P` holds of some state, then `r[v/z] : P ! ε` gives `r[w/z] : P ! ε`. -/
theorem Graded.CDerOn.rewrite_typing_at {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
    (r : CTm9BA T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.simAt hs hn hE hE' (CTm9BA.simAt_subst₁ r hv)

/-- `rewrite` for the typing of a label term, beside a frame: for two values equal where the frame
has a state. -/
theorem Graded.CDerOn.rewrite_typing_lab_at {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
    (t : CTm9BA T (A :: Γ) ξ.c l (.lab k)) {v w : Tm S .pure ξ.ctx A}
    {M : LTyRD16 T.parts Γ k} (F : CAssnD16 T Γ)
    (hv : ∀ γ, (F.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) (t.subst₁ w) (M.star F)) :=
  h.simAt_lab hs hn hE hE' F (CTm9BA.simAt_subst₁ t hv)

/-- **The rule `rewrite` with the typing of one side**: the typing of the other side is
derivable. -/
theorem Graded.CDerOn.rewrite_left {b : Bool} (hc : R b .rewrite) {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (r.subst₁ v) (r.subst₁ w) P) :=
  .rewrite hc r hv h (h.rewrite_typing_at hs hn hE hE' r hv)

end Ref

end SSA
