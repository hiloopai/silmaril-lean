module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaSimAt.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaSimAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSimAt.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA.SimAt

/-- A stronger property of the environment. -/
theorem mono {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {ψ : I.env Γ → Prop}, (∀ γ, ψ γ → φ γ) → SimAt ψ r r' :=
  @proof_mono 𝔸 _ _ S W _ I T Γ ξ ξ' φ l P r r' h

/-- **Instances of related terms are related**, by two substitutions that are equal on the logical
terms where the property holds of the environment, and the property of the terms holds of the
environment of the substitution. -/
theorem subst {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} (σ : MSubst ξ ζ) (σ' : MSubst ξ' ζ')
      {ψ : I.env Δ → Prop}, (∀ δ, ψ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      (∀ δ, ψ δ → φ (I.substEnv σ.all δ)) → SimAt ψ (r.subst σ) (r'.subst σ') :=
  @proof_subst 𝔸 _ _ S W _ I T Γ ξ ξ' φ l P r r' h

/-- Weakenings of related terms are related. -/
theorem wk {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wk (A := A)) r'.wk :=
  proof_wk h A

/-- Weakenings by a ghost variable of related terms are related. -/
theorem wkG {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm9BA T Γ ξ l P} {r' : CTm9BA T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wkG (A := A)) r'.wkG :=
  proof_wkG h A

end CTm9BA.SimAt

/-- **Two instances of a term, by substitutions equal where `φ` holds, are
related where `φ` holds.** -/
theorem CTm9BA.simAt_subst : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (r : CTm9BA T Γ ξ l P) →
    ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} {σ : MSubst ξ ζ} {σ' : MSubst ξ ζ'} {φ : I.env Δ → Prop},
      (∀ δ, φ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      CTm9BA.SimAt φ (r.subst σ) (r.subst σ') :=
  @CTm9BA.proof_simAt_subst 𝔸 _ _ S W _ I T

variable {𝓔 : CEffAlg9BA T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The theorem, in the form of the induction. -/
theorem CDerOn9BA.simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) : j.SimAtOK Sg Ax R :=
  CDerOn9BA.proof_simAtOK hs hn hE hE' h

variable {Γ : Ctx S} {ξ : Comp Γ} {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
  (hn : R false .narrowReg)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hs hn hE hE'

/-- **A typing of a region at `P` is a typing of every region that is the same where `P` has a
state**: the same but for values and annotations equal at the environments at which `P` holds of
some state.  For rules that have `narrow`, `sub-effect` and no rule `eq-effect`. -/
theorem CDerOn9BA.simAt {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {ξ' : Comp Γ}
    {r : CTm9BA T Γ ξ l .reg} {r' : CTm9BA T Γ ξ' l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε))
    (hr : r.SimAt (fun γ : I.env Γ => (P.sat γ).Nonempty) r') :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L r' P ε) := by
  have h₁ := h.simAtOK hs hn hE hE' (AssnD16.emp.and P.ceil) _ r' (hr.mono fun _ ⟨_, _, hne⟩ => hne)
  rw [CAssnD16.star_emp_ceil_self] at h₁
  exact .narrowReg hn μ h₁ (SubDD16.star_emp_ceil P L)

omit hs hn hE hE' in
/-- Two instances of a term, by values equal where `φ` holds. -/
theorem CTm9BA.simAt_subst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l K)
    {v w : Tm S .pure ξ.ctx A} {φ : I.env Γ → Prop}
    (hv : ∀ γ, φ γ → I.val v.lg γ = I.val w.lg γ) : CTm9BA.SimAt φ (r.subst₁ v) (r.subst₁ w) :=
  CTm9BA.simAt_subst r fun γ hγ => by erw [I.substEnv_cons, I.substEnv_cons, hv γ hγ]

/-- The same for a label term, which has no precondition: beside a frame, for a term that is the
same where the frame has a state. -/
theorem CDerOn9BA.simAt_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {ξ' : Comp Γ} {t : CTm9BA T Γ ξ l (.lab k)} {t' : CTm9BA T Γ ξ' l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (F : CAssnD16 T Γ) (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M))
    (ht : t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t') :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F)) :=
  h.simAtOK hs hn hE hE' F _ t' ht

omit hs hn hE hE' in
/-- A term weakened by a computational variable and by a ghost variable: the same term, at the two
markings. -/
theorem CTm9BA.simAt_wk_wkG {l : S.LTy} {K : S.CTy} {A : S.Ty} (t : CTm9BA T Γ ξ l K)
    (φ : I.env (A :: Γ) → Prop) : CTm9BA.SimAt φ (t.wk (A := A)) t.wkG := by
  rw [CTm9BA.wk_eq_subst, CTm9BA.wkG_eq_subst]
  exact CTm9BA.simAt_subst t fun _ _ => rfl

/-- **The marking of a variable that a region does not have** (notes/concurrent/theorems.md
(S3′)): the typing of a region weakened by a computational variable is a typing of the region
weakened by a ghost variable.  So the rule `∃`, whose variable is a ghost variable, applies to a
variable that a former of the program binds, when the region does not have it.

No proof uses this statement yet: `arr-η` (`Conc/MetaEta.lean`) uses the one for a label term,
`CDerOn.ghost_lab`, and `sum-η` uses `CDerOn.simAt` directly. -/
theorem CDerOn9BA.ghost_reg {μ : Mode} {l : S.LTy} {A : S.Ty} {L : LTyRD16 T.parts (A :: Γ) l}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T (A :: Γ)} {ε : 𝓔.E (A :: Γ)}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.wk (A := A)) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L r.wkG P ε) :=
  h.simAt hs hn hE hE' (CTm9BA.simAt_wk_wkG r _)

/-- The same for a label term. -/
theorem CDerOn9BA.ghost_lab {μ : Mode} {l k : S.LTy} {A : S.Ty} {L : LTyRD16 T.parts (A :: Γ) l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L (t.wk (A := A)) M)) :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ L t.wkG M) := by
  have h₁ := h.simAt_lab hs hn hE hE' AssnD16.emp (CTm9BA.simAt_wk_wkG t _)
  rwa [LTyRD16.star_emp, LTyRD16.star_emp] at h₁

/-- **`rewrite` for typing** (notes/concurrent/theorems.md (S7)): if `v = w` at the environments
at which `P` holds of some state, then `r[v/z] : P ! ε` gives `r[w/z] : P ! ε`. -/
theorem CDerOn9BA.rewrite_typing_at {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
    (r : CTm9BA T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.simAt hs hn hE hE' (CTm9BA.simAt_subst₁ r hv)

/-- `rewrite` for the typing of a label term, beside a frame: for two values equal where the frame
has a state. -/
theorem CDerOn9BA.rewrite_typing_lab_at {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
    (t : CTm9BA T (A :: Γ) ξ.c l (.lab k)) {v w : Tm S .pure ξ.ctx A}
    {M : LTyRD16 T.parts Γ k} (F : CAssnD16 T Γ)
    (hv : ∀ γ, (F.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ (L.star F) (t.subst₁ w) (M.star F)) :=
  h.simAt_lab hs hn hE hE' F (CTm9BA.simAt_subst₁ t hv)

/-- **The rule `rewrite` with the typing of one side**: the typing of the other side is
derivable. -/
theorem CDerOn9BA.rewrite_left {b : Bool} (hc : R b .rewrite) {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (r.subst₁ v) (r.subst₁ w) P) :=
  .rewrite hc r hv h (h.rewrite_typing_at hs hn hE hE' r hv)

end Ref

end SSA
