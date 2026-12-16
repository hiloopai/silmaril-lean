module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Typed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Typed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-- A statement of all current views and RA parts over a set of SC parts, with the names known, is
a statement of the SC parts.  From RA to SC the RA part is the lift of the SC part, at the view of
the lift. -/
theorem forall_parts_iff {Pre : Set (LPart 𝔸 W T.Fml)} {D : Finset 𝔸}
    {A : RA.View 𝔸 → LPart 𝔸 Mem T.Fml → Prop} {B : LPart 𝔸 W T.Fml → Prop}
    (hAB : ∀ V q, R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
      (A V q ↔ B (eraseL R q))) :
    (∀ V q, eraseL R q ∈ Pre → R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
        A V q) ↔
      ∀ q ∈ Pre, supp (𝔸 := 𝔸) q.1 ⊆ D → B q :=
  proof_forall_parts_iff R hAB

section Sem

variable {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- RA validity of a region is SC validity, for any denotation and any assertion before. -/
theorem rValidReg_iff_sem {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidReg R L den Pre ↔ ∀ γ : I.env Γ, ∀ q ∈ Pre γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
      supp (𝔸 := 𝔸) q.1 ⊆ D → SafeAtD16 L γ D (den γ) q :=
  proof_rValidReg_iff_sem R

/-- RA validity of a term with an exit is SC validity. -/
theorem rValidLab_iff_sem {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLab R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ Pre γ e, ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D → SafeAtD16 L γ D (den γ e) q :=
  proof_rValidLab_iff_sem R

/-- RA validity of a region is SC validity, in the total mode. -/
theorem rValidRegT_iff_sem {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidRegT R L den Pre ↔ ∀ γ : I.env Γ, ∀ q ∈ Pre γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
      supp (𝔸 := 𝔸) q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtTD16 L γ D (den γ) q m O :=
  proof_rValidRegT_iff_sem R

/-- RA validity of a term with an exit is SC validity, in the total mode. -/
theorem rValidLabT_iff_sem {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLabT R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ Pre γ e, ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ),
      q.2.Allows m O → SafeAtTD16 L γ D (den γ e) q m O :=
  proof_rValidLabT_iff_sem R

/-! ## For a term -/

/-- `Γ | k : L ⊨ r : P` in the RA model exactly if in the SC model. -/
theorem rValidReg_iff {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} :
    RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidRegD16 L r P :=
  proof_rValidReg_iff R

/-- `Γ | k : L ⊨ t : M` in the RA model exactly if in the SC model. -/
theorem rValidLab_iff {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLabD16 L t M :=
  proof_rValidLab_iff R

/-- `Γ | k : L ⊨↓ r : P` in the RA model exactly if in the SC model. -/
theorem rValidRegT_iff {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} :
    RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidRegTD16 L r P :=
  proof_rValidRegT_iff R

/-- `Γ | k : L ⊨↓ t : M` in the RA model exactly if in the SC model. -/
theorem rValidLabT_iff {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLabTD16 L t M :=
  proof_rValidLabT_iff R

end Sem

variable {𝓔 : CEffAlgD16 T}

/-- The safety clause of a judgement holds in the RA model exactly if it holds in the SC model. -/
theorem CJudgD16.rSafe_iff (j : CJudgD16 T 𝓔) : CJudgD16.RSafe R j ↔ j.Safe :=
  CJudgD16.proof_rSafe_iff R j

/-- A judgement that has its meaning in the SC model is valid in the RA model. -/
theorem CJudgD16.Sem.rSafe {E : Bool → EqSemD16 T} {Es : EffSemD16 I} {j : CJudgD16 T 𝓔}
    (h : j.Sem E Es) : CJudgD16.RSafe R j :=
  (CJudgD16.rSafe_iff R j).2 h.valid.1

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- **(RA-T1)**: a judgement derivable with the rules `Rl` is valid in the RA model: every typing
rule is sound for RA-safety.  The hypotheses are those of `CDerOn.sound`, but for the four on the
machine of the model, which the RA machine gives (`RA/GhostBase.lean`, `Over.sc_w1`). -/
theorem CDerOnD16.sound_ra (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensD16 Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax Rl j) : CJudgD16.RSafe R j :=
  (CDerOnD16.sound E (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R) hSg hG hLaw hK hDet hU hUN h).rSafe R

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- A judgement of the standard model that has its meaning is valid for the RA machine with the
ghost step, `overT 𝔸`. -/
theorem rSafe_overT {𝓔 : CEffAlgD16 (Std.thrD16 𝔸)} {E : Bool → EqSemD16 (Std.thrD16 𝔸)}
    {Es : EffSemD16 (Std.modelD16 𝔸)} {j : CJudgD16 (Std.thrD16 𝔸) 𝓔} (h : j.Sem E Es) :
    CJudgD16.RSafe (overT 𝔸) j :=
  h.rSafe (overT 𝔸)

/-- **(RA-T1) at the standard model**: a judgement derivable from the specifications of the
standard actions is valid for `overT 𝔸`. -/
theorem sound_ra_std {𝓔 : CEffAlgD16 (Std.thrD16 𝔸)} {Ax : CAxD16 (Std.thrD16 𝔸)}
    (E : Bool → EqSemD16 (Std.thrD16 𝔸)) {Es : EffSemD16 (Std.modelD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}
    (hG : EffGensD16 Es (Std.specsD16 𝔸) 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudgD16 (Std.thrD16 𝔸) 𝓔} (h : CDerOnD16 (Std.specsD16 𝔸) 𝓔 Ax Rl j) :
    CJudgD16.RSafe (overT 𝔸) j :=
  CDerOnD16.sound_ra (overT 𝔸) E Std.specs_validD16
    hG hLaw hK hDet hU hUN h

end RAV

end SSA
