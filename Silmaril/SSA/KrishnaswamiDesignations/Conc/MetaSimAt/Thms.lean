module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSimAt.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaSimAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

section EqOn

variable {Γ : Ctx S} {ξ : Comp Γ}

namespace CAssn

variable {φ : I.env Γ → Prop} {X Y X' Y' : CAssn T Γ}

/-- A state of `X ∗ (emp ∧ ⌈P⌉)` is a state of `X`, where `P` has a state. -/
theorem mem_star_emp_ceil {P : CAssn T Γ} {γ : I.env Γ} {w : LPart 𝔸 W T.Fml} :
    w ∈ (X.star (Assn.emp.and P.ceil)).sat γ ↔ w ∈ X.sat γ ∧ (P.sat γ).Nonempty :=
  proof_mem_star_emp_ceil

/-- The assertions of `ro-inv`, with the premise beside `emp ∧ ⌈F⌉`. -/
theorem roInv_eq (P F' F₀ F : CAssn T Γ) :
    ((P.star (Assn.emp.and F.ceil)).and F').star (F₀.star F) = (P.and F').star (F₀.star F) :=
  proof_roInv_eq P F' F₀ F

/-- `P ∗ (emp ∧ ⌈P⌉)` is `P`. -/
theorem star_emp_ceil_self (P : CAssn T Γ) : P.star (Assn.emp.and P.ceil) = P :=
  Assn.ext fun _ => Set.ext fun w =>
    ⟨fun hw => (mem_star_emp_ceil.1 hw).1, fun hw => mem_star_emp_ceil.2 ⟨hw, w, hw⟩⟩

/-! The assertions of the rules -/

theorem eqOn_subst {A : S.Ty} (P : CAssn T (A :: Γ)) {v v' : Tm S .pure Γ A}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) : CAssn.EqOn φ (P.subst v) (P.subst v') :=
  proof_eqOn_subst P hv

theorem eqOn_eqTop {A : S.Ty} {v v' : Tm S .pure Γ A} (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (A :: Γ) => φ γ.1) (Assn.eqTop v) (Assn.eqTop v') :=
  proof_eqOn_eqTop hv

theorem eqOn_pairTop {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (B :: A :: Γ) => φ γ.1.1) (Assn.pairTop v)
      (Assn.pairTop v') :=
  proof_eqOn_pairTop hv

theorem eqOn_inlTop {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (A :: Γ) => φ γ.1) (Assn.inlTop v) (Assn.inlTop v') :=
  proof_eqOn_inlTop hv

theorem eqOn_inrTop {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (T := T) (fun γ : I.env (B :: Γ) => φ γ.1) (Assn.inrTop v) (Assn.inrTop v') :=
  proof_eqOn_inrTop hv

theorem eqOn_preAt {f : S.EOp} (sp : Spec I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn φ (liftA T (sp.preAt v e)) (liftA T (sp.preAt v' e)) :=
  proof_eqOn_preAt sp e hv

theorem eqOn_postAt {f : S.EOp} (sp : Spec I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (fun γ : I.env (S.etrg f :: Γ) => φ γ.1) (liftA T (sp.postAt v e))
      (liftA T (sp.postAt v' e)) :=
  proof_eqOn_postAt sp e hv

/-- The assertion of an annotation at a witness. -/
theorem eqOn_liftA_subst {A : S.Ty} {P P' : Assn I (A :: Γ)} (e : Tm S .pure Γ A)
    (hP : ∀ γ : I.env (A :: Γ), φ γ.1 → P.sat γ = P'.sat γ) :
    CAssn.EqOn φ (liftA T (P.subst e)) (liftA T (P'.subst e)) :=
  proof_eqOn_liftA_subst e hP

theorem eqOn_assn {Q Q' : FmlIn T Γ} (hQ : ∀ γ, φ γ → Q.at γ = Q'.at γ) :
    CAssn.EqOn φ Q.assn Q'.assn :=
  proof_eqOn_assn hQ

theorem eqOn_handle {v v' : Tm S .pure Γ (.base T.tid)} {Q Q' : FmlIn T Γ}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) (hQ : ∀ γ, φ γ → Q.at γ = Q'.at γ) :
    CAssn.EqOn φ (handle v Q) (handle v' Q') :=
  proof_eqOn_handle hv hQ

theorem eqOn_cellA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    {v v' : Tm S .pure Γ (.base T.lck)} {R R' : FmlIn T Γ}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) (hR : ∀ γ, φ γ → R.at γ = R'.at γ) :
    CAssn.EqOn φ (cellA q hq hq' s v R) (cellA q hq hq' s v' R') :=
  proof_eqOn_cellA q hq hq' s hv hR

/-- The precondition of the child of a `fork`, for a second annotation: the first precondition,
with a pure `Φ`, beside the pure facts of the precondition of the parent, is the second one with
those pure facts. -/
theorem fork_child_pre {P P' : FmlIn T Γ} {O F₁ Φ : CAssn T Γ} (hΦ : Φ.IsPure)
    (hent : (P.assn.star F₁).Entails Φ) (hP : ∀ γ, (F₁.sat γ).Nonempty → P.at γ = P'.at γ) :
    ((O.star P.assn).and Φ).star (Assn.emp.and (P.assn.star F₁).ceil) =
      (O.star P'.assn).and (P'.assn.star F₁).ceil :=
  proof_fork_child_pre hΦ hent hP

/-- The postcondition of the child of a `fork`, for a second annotation. -/
theorem fork_child_post {A : S.Ty} {Q Q' : FmlIn T Γ} {O : CAssn T (A :: Γ)} {P₁ : CAssn T Γ}
    (hQ : ∀ γ, (P₁.sat γ).Nonempty → Q.at γ = Q'.at γ) :
    ((O.star Q.wk.assn).star (Assn.emp.and P₁.ceil).wk).Entails (O.star Q'.wk.assn) :=
  proof_fork_child_post hQ

end CAssn

/-- Two annotations with the same states at an environment have the same family there. -/
theorem Assn.fam_congr {A : S.Ty} {P P' : Assn I (A :: Γ)} {γ : I.env Γ}
    (h : ∀ a, P.sat (γ, a) = P'.sat (γ, a)) : P.fam γ = P'.fam γ :=
  Assn.proof_fam_congr h

/-- The label types of `ro-inv`, with the premise beside `emp ∧ ⌈F⌉`. -/
theorem LTyR.roInv_eq (F' F₀ F : CAssn T Γ) : {l : S.LTy} → (L : LTyR T.parts Γ l) →
    ((L.star (Assn.emp.and F.ceil)).and F').star (F₀.star F) = (L.and F').star (F₀.star F) :=
  @LTyR.proof_roInv_eq 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ F' F₀ F

/-- A label type is below the one beside `emp ∧ ⌈P⌉`. -/
theorem SubD.star_emp_ceil (P : CAssn T Γ) : {l : S.LTy} → (L : LTyR T.parts Γ l) →
    SubD L (L.star (Assn.emp.and P.ceil)) :=
  @SubD.proof_star_emp_ceil 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ P

end EqOn

namespace CTm.SimAt

/-- A stronger property of the environment. -/
theorem mono {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {ψ : I.env Γ → Prop}, (∀ γ, ψ γ → φ γ) → SimAt ψ r r' :=
  @proof_mono 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ ξ ξ' φ l P r r' h

/-- **Instances of related terms are related**, by two substitutions that are equal on the logical
terms where the property holds of the environment, and the property of the terms holds of the
environment of the substitution. -/
theorem subst {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P}
    (h : SimAt φ r r') : ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} (σ : MSubst ξ ζ) (σ' : MSubst ξ' ζ')
      {ψ : I.env Δ → Prop}, (∀ δ, ψ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      (∀ δ, ψ δ → φ (I.substEnv σ.all δ)) → SimAt ψ (r.subst σ) (r'.subst σ') :=
  @proof_subst 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ ξ ξ' φ l P r r' h

/-- Weakenings of related terms are related. -/
theorem wk {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wk (A := A)) r'.wk :=
  proof_wk h A

/-- Weakenings by a ghost variable of related terms are related. -/
theorem wkG {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy}
    {r : CTm T Γ ξ l P} {r' : CTm T Γ ξ' l P} (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wkG (A := A)) r'.wkG :=
  proof_wkG h A

end CTm.SimAt

/-- **Two instances of a term, by substitutions equal where `φ` holds, are
related where `φ` holds.** -/
theorem CTm.simAt_subst : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (r : CTm T Γ ξ l P) →
    ∀ {Δ : Ctx S} {ζ ζ' : Comp Δ} {σ : MSubst ξ ζ} {σ' : MSubst ξ ζ'} {φ : I.env Δ → Prop},
      (∀ δ, φ δ → I.substEnv σ.all δ = I.substEnv σ'.all δ) →
      CTm.SimAt φ (r.subst σ) (r.subst σ') :=
  @CTm.proof_simAt_subst 𝔸 _ _ S 𝒟 𝒩 W _ I T

variable {𝓔 : CEffAlg T}

variable {Sg : Specs I} {Ax : CAx T}

/-- The theorem, in the form of the induction. -/
theorem CDerOn.simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.SimAtOK Sg Ax R :=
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

omit hs hn hE hE' in
/-- Two instances of a term, by values equal where `φ` holds. -/
theorem CTm.simAt_subst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l K)
    {v w : Tm S .pure ξ.ctx A} {φ : I.env Γ → Prop}
    (hv : ∀ γ, φ γ → I.val v.lg γ = I.val w.lg γ) : CTm.SimAt φ (r.subst₁ v) (r.subst₁ w) :=
  CTm.simAt_subst r fun γ hγ => by erw [I.substEnv_cons, I.substEnv_cons, hv γ hγ]

/-- The same for a label term, which has no precondition: beside a frame, for a term that is the
same where the frame has a state. -/
theorem CDerOn.simAt_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {ξ' : Comp Γ} {t : CTm T Γ ξ l (.lab k)} {t' : CTm T Γ ξ' l (.lab k)}
    {M : LTyR T.parts Γ k} (F : CAssn T Γ) (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (ht : t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t') :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F)) :=
  h.simAtOK hs hn hE hE' F _ t' ht

omit hs hn hE hE' in
/-- A term weakened by a computational variable and by a ghost variable: the same term, at the two
markings. -/
theorem CTm.simAt_wk_wkG {l : S.LTy} {K : S.CTy} {A : S.Ty} (t : CTm T Γ ξ l K)
    (φ : I.env (A :: Γ) → Prop) : CTm.SimAt φ (t.wk (A := A)) t.wkG := by
  rw [CTm.wk_eq_subst, CTm.wkG_eq_subst]
  exact CTm.simAt_subst t fun _ _ => rfl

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

end SSA.Designated
