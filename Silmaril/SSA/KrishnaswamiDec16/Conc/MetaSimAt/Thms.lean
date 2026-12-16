module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaSimAt.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaSimAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSimAt.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section EqOn

variable {Γ : Ctx S}

namespace CAssnD16

variable {φ : I.env Γ → Prop} {X Y X' Y' : CAssnD16 T Γ}

/-- A state of `X ∗ (emp ∧ ⌈P⌉)` is a state of `X`, where `P` has a state. -/
theorem mem_star_emp_ceil {P : CAssnD16 T Γ} {γ : I.env Γ} {w : LPart 𝔸 W T.Fml} :
    w ∈ (X.star (AssnD16.emp.and P.ceil)).sat γ ↔ w ∈ X.sat γ ∧ (P.sat γ).Nonempty :=
  proof_mem_star_emp_ceil

/-- The assertions of `ro-inv`, with the premise beside `emp ∧ ⌈F⌉`. -/
theorem roInv_eq (P F' F₀ F : CAssnD16 T Γ) :
    ((P.star (AssnD16.emp.and F.ceil)).and F').star (F₀.star F) = (P.and F').star (F₀.star F) :=
  proof_roInv_eq P F' F₀ F

/-- `P ∗ (emp ∧ ⌈P⌉)` is `P`. -/
theorem star_emp_ceil_self (P : CAssnD16 T Γ) : P.star (AssnD16.emp.and P.ceil) = P :=
  AssnD16.ext fun _ => Set.ext fun w =>
    ⟨fun hw => (mem_star_emp_ceil.1 hw).1, fun hw => mem_star_emp_ceil.2 ⟨hw, w, hw⟩⟩

/-! The assertions of the rules -/

theorem eqOn_subst {A : S.Ty} (P : CAssnD16 T (A :: Γ)) {v v' : Tm S .pure Γ A}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) : CAssnD16.EqOn φ (P.subst v) (P.subst v') :=
  proof_eqOn_subst P hv

theorem eqOn_eqTop {A : S.Ty} {v v' : Tm S .pure Γ A} (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssnD16.EqOn (T := T) (fun γ : I.env (A :: Γ) => φ γ.1) (AssnD16.eqTop v) (AssnD16.eqTop v') :=
  proof_eqOn_eqTop hv

theorem eqOn_pairTop {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssnD16.EqOn (T := T) (fun γ : I.env (B :: A :: Γ) => φ γ.1.1) (AssnD16.pairTop v)
      (AssnD16.pairTop v') :=
  proof_eqOn_pairTop hv

theorem eqOn_inlTop {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssnD16.EqOn (T := T) (fun γ : I.env (A :: Γ) => φ γ.1) (AssnD16.inlTop v) (AssnD16.inlTop v') :=
  proof_eqOn_inlTop hv

theorem eqOn_inrTop {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssnD16.EqOn (T := T) (fun γ : I.env (B :: Γ) => φ γ.1) (AssnD16.inrTop v) (AssnD16.inrTop v') :=
  proof_eqOn_inrTop hv

theorem eqOn_preAt {f : S.EOp} (sp : SpecD16 I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssnD16.EqOn φ (liftAD16 T (sp.preAt v e)) (liftAD16 T (sp.preAt v' e)) :=
  proof_eqOn_preAt sp e hv

theorem eqOn_postAt {f : S.EOp} (sp : SpecD16 I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssnD16.EqOn (fun γ : I.env (S.etrg f :: Γ) => φ γ.1) (liftAD16 T (sp.postAt v e))
      (liftAD16 T (sp.postAt v' e)) :=
  proof_eqOn_postAt sp e hv

/-- The assertion of an annotation at a witness. -/
theorem eqOn_liftA_subst {A : S.Ty} {P P' : AssnD16 I (A :: Γ)} (e : Tm S .pure Γ A)
    (hP : ∀ γ : I.env (A :: Γ), φ γ.1 → P.sat γ = P'.sat γ) :
    CAssnD16.EqOn φ (liftAD16 T (P.subst e)) (liftAD16 T (P'.subst e)) :=
  proof_eqOn_liftA_subst e hP

theorem eqOn_assn {Q Q' : FmlInD16 T Γ} (hQ : ∀ γ, φ γ → Q.at γ = Q'.at γ) :
    CAssnD16.EqOn φ Q.assn Q'.assn :=
  proof_eqOn_assn hQ

theorem eqOn_handle {v v' : Tm S .pure Γ (.base T.tid)} {Q Q' : FmlInD16 T Γ}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) (hQ : ∀ γ, φ γ → Q.at γ = Q'.at γ) :
    CAssnD16.EqOn φ (handleD16 v Q) (handleD16 v' Q') :=
  proof_eqOn_handle hv hQ

theorem eqOn_cellA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    {v v' : Tm S .pure Γ (.base T.lck)} {R R' : FmlInD16 T Γ}
    (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) (hR : ∀ γ, φ γ → R.at γ = R'.at γ) :
    CAssnD16.EqOn φ (cellAD16 q hq hq' s v R) (cellAD16 q hq hq' s v' R') :=
  proof_eqOn_cellA q hq hq' s hv hR

/-- The precondition of the child of a `fork`, for a second annotation: the first precondition,
with a pure `Φ`, beside the pure facts of the precondition of the parent, is the second one with
those pure facts. -/
theorem fork_child_pre {P P' : FmlInD16 T Γ} {O F₁ Φ : CAssnD16 T Γ} (hΦ : Φ.IsPure)
    (hent : (P.assn.star F₁).Entails Φ) (hP : ∀ γ, (F₁.sat γ).Nonempty → P.at γ = P'.at γ) :
    ((O.star P.assn).and Φ).star (AssnD16.emp.and (P.assn.star F₁).ceil) =
      (O.star P'.assn).and (P'.assn.star F₁).ceil :=
  proof_fork_child_pre hΦ hent hP

/-- The postcondition of the child of a `fork`, for a second annotation. -/
theorem fork_child_post {A : S.Ty} {Q Q' : FmlInD16 T Γ} {O : CAssnD16 T (A :: Γ)} {P₁ : CAssnD16 T Γ}
    (hQ : ∀ γ, (P₁.sat γ).Nonempty → Q.at γ = Q'.at γ) :
    ((O.star Q.wk.assn).star (AssnD16.emp.and P₁.ceil).wk).Entails (O.star Q'.wk.assn) :=
  proof_fork_child_post hQ

end CAssnD16

/-- Two annotations with the same states at an environment have the same family there. -/
theorem AssnD16.fam_congr {A : S.Ty} {P P' : AssnD16 I (A :: Γ)} {γ : I.env Γ}
    (h : ∀ a, P.sat (γ, a) = P'.sat (γ, a)) : P.fam γ = P'.fam γ :=
  AssnD16.proof_fam_congr h

/-- The label types of `ro-inv`, with the premise beside `emp ∧ ⌈F⌉`. -/
theorem LTyRD16.roInv_eq (F' F₀ F : CAssnD16 T Γ) : {l : S.LTy} → (L : LTyRD16 T.parts Γ l) →
    ((L.star (AssnD16.emp.and F.ceil)).and F').star (F₀.star F) = (L.and F').star (F₀.star F) :=
  @LTyRD16.proof_roInv_eq 𝔸 _ _ S W _ I T Γ F' F₀ F

/-- A label type is below the one beside `emp ∧ ⌈P⌉`. -/
theorem SubDD16.star_emp_ceil (P : CAssnD16 T Γ) : {l : S.LTy} → (L : LTyRD16 T.parts Γ l) →
    SubDD16 L (L.star (AssnD16.emp.and P.ceil)) :=
  @SubDD16.proof_star_emp_ceil 𝔸 _ _ S W _ I T Γ P

end EqOn

namespace CTmD16.SimAt

/-- A stronger property of the environment. -/
theorem mono {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy} {r r' : CTmD16 T Γ l P}
    (h : SimAt φ r r') : ∀ {ψ : I.env Γ → Prop}, (∀ γ, ψ γ → φ γ) → SimAt ψ r r' :=
  @proof_mono 𝔸 _ _ S W _ I T Γ φ l P r r' h

/-- **Instances of related terms are related**, where the property holds of the environment of the
substitution. -/
theorem subst {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy} {r r' : CTmD16 T Γ l P}
    (h : SimAt φ r r') : ∀ {Δ : Ctx S} (σ : Subst Γ Δ) {ψ : I.env Δ → Prop},
      (∀ δ, ψ δ → φ (I.substEnv σ δ)) → SimAt ψ (r.subst σ) (r'.subst σ) :=
  @proof_subst 𝔸 _ _ S W _ I T Γ φ l P r r' h

/-- Weakenings of related terms are related. -/
theorem wk {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {P : S.CTy} {r r' : CTmD16 T Γ l P}
    (h : SimAt φ r r') (A : S.Ty) :
    SimAt (fun γ : I.env (A :: Γ) => φ γ.1) (r.wk (A := A)) r'.wk :=
  proof_wk h A

end CTmD16.SimAt

/-- **Two instances of a term, by substitutions equal where `φ` holds, are
related where `φ` holds.** -/
theorem CTmD16.simAt_subst : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (r : CTmD16 T Γ l P) →
    ∀ {Δ : Ctx S} {σ σ' : Subst Γ Δ} {φ : I.env Δ → Prop},
      (∀ δ, φ δ → I.substEnv σ δ = I.substEnv σ' δ) → CTmD16.SimAt φ (r.subst σ) (r.subst σ') :=
  @CTmD16.proof_simAt_subst 𝔸 _ _ S W _ I T

variable {𝓔 : CEffAlgD16 T}

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- The theorem, in the form of the induction. -/
theorem CDerOnD16.simAtOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hn : R false .narrowReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.SimAtOK Sg Ax R :=
  CDerOnD16.proof_simAtOK hs hn hE hE' h

variable {Γ : Ctx S} {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
  (hn : R false .narrowReg)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hs hn hE hE'

/-- **A typing of a region at `P` is a typing of every region that is the same where `P` has a
state**: the same but for values and annotations equal at the environments at which `P` holds of
some state.  For rules that have `narrow`, `sub-effect` and no rule `eq-effect`. -/
theorem CDerOnD16.simAt {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε))
    (hr : r.SimAt (fun γ : I.env Γ => (P.sat γ).Nonempty) r') :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L r' P ε) := by
  have h₁ := h.simAtOK hs hn hE hE' (AssnD16.emp.and P.ceil) r' (hr.mono fun _ ⟨_, _, hne⟩ => hne)
  rw [CAssnD16.star_emp_ceil_self] at h₁
  exact .narrowReg hn μ h₁ (SubDD16.star_emp_ceil P L)

omit hs hn hE hE' in
/-- Two instances of a term, by values equal where `φ` holds. -/
theorem CTmD16.simAt_subst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTmD16 T (A :: Γ) l K)
    {v w : Tm S .pure Γ A} {φ : I.env Γ → Prop}
    (hv : ∀ γ, φ γ → I.val v γ = I.val w γ) : CTmD16.SimAt φ (r.subst₁ v) (r.subst₁ w) :=
  CTmD16.simAt_subst r fun γ hγ => by rw [I.substEnv_cons, I.substEnv_cons, hv γ hγ]

/-- The same for a label term, which has no precondition: beside a frame, for a term that is the
same where the frame has a state. -/
theorem CDerOnD16.simAt_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (F : CAssnD16 T Γ)
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M))
    (ht : t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t') :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F)) :=
  h.simAtOK hs hn hE hE' F t' ht

/-- **`rewrite` for typing** (notes/concurrent/theorems.md (S7)): if `v = w` at the environments
at which `P` holds of some state, then `r[v/z] : P ! ε` gives `r[w/z] : P ! ε`. -/
theorem CDerOnD16.rewrite_typing_at {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
    (r : CTmD16 T (A :: Γ) l .reg) {v w : Tm S .pure Γ A} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ)
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.simAt hs hn hE hE' (CTmD16.simAt_subst₁ r hv)

/-- `rewrite` for the typing of a label term, beside a frame: for two values equal where the frame
has a state. -/
theorem CDerOnD16.rewrite_typing_lab_at {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
    (t : CTmD16 T (A :: Γ) l (.lab k)) {v w : Tm S .pure Γ A}
    {M : LTyRD16 T.parts Γ k} (F : CAssnD16 T Γ)
    (hv : ∀ γ, (F.sat γ).Nonempty → I.val v γ = I.val w γ)
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.star F) (t.subst₁ w) (M.star F)) :=
  h.simAt_lab hs hn hE hE' F (CTmD16.simAt_subst₁ t hv)

/-- **The rule `rewrite` with the typing of one side**: the typing of the other side is
derivable. -/
theorem CDerOnD16.rewrite_left {b : Bool} (hc : R b .rewrite) {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg) {v w : Tm S .pure Γ A}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ)
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (r.subst₁ v) (r.subst₁ w) P) :=
  .rewrite hc r hv h (h.rewrite_typing_at hs hn hE hE' r hv)

end Ref

end SSA
