module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.RA.Typed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type}
  [NomSepAlg 𝔸 Mem]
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

variable {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- RA validity of a region is SC validity, for any denotation and any assertion before. -/
theorem rValidReg_iff_sem {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidReg R L den Pre ↔ ∀ γ : I.env Γ, ∀ q ∈ Pre γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
      supp (𝔸 := 𝔸) q.1 ⊆ D → SafeAt L γ D (den γ) q :=
  proof_rValidReg_iff_sem R

/-- RA validity of a term with an exit is SC validity. -/
theorem rValidLab_iff_sem {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLab R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ Pre γ e, ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D → SafeAt L γ D (den γ e) q :=
  proof_rValidLab_iff_sem R

/-- RA validity of a region is SC validity, in the total mode. -/
theorem rValidRegT_iff_sem {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidRegT R L den Pre ↔ ∀ γ : I.env Γ, ∀ q ∈ Pre γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
      supp (𝔸 := 𝔸) q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtT L γ D (den γ) q m O :=
  proof_rValidRegT_iff_sem R

/-- RA validity of a term with an exit is SC validity, in the total mode. -/
theorem rValidLabT_iff_sem {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLabT R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ Pre γ e, ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ),
      q.2.Allows m O → SafeAtT L γ D (den γ e) q m O :=
  proof_rValidLabT_iff_sem R

/-! ## For a term -/

/-- `Γ | k : L ⊨ r : P` in the RA model exactly if in the SC model. -/
theorem rValidReg_iff {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidReg L r P :=
  proof_rValidReg_iff R

/-- `Γ | k : L ⊨ t : M` in the RA model exactly if in the SC model. -/
theorem rValidLab_iff {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLab L t M :=
  proof_rValidLab_iff R

/-- `Γ | k : L ⊨↓ r : P` in the RA model exactly if in the SC model. -/
theorem rValidRegT_iff {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidRegT L r P :=
  proof_rValidRegT_iff R

/-- `Γ | k : L ⊨↓ t : M` in the RA model exactly if in the SC model. -/
theorem rValidLabT_iff {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLabT L t M :=
  proof_rValidLabT_iff R

end Sem

variable {𝓔 : CEffAlg T}

/-- The safety clause of a judgement holds in the RA model exactly if it holds in the SC model. -/
theorem CJudg.rSafe_iff (j : CJudg T 𝓔) : CJudg.RSafe R j ↔ j.Safe :=
  CJudg.proof_rSafe_iff R j

/-- A judgement that has its meaning in the SC model is valid in the RA model. -/
theorem CJudg.Sem.rSafe {E : Bool → EqSem T} {Es : EffSem I} {j : CJudg T 𝓔}
    (h : j.Sem E Es) : CJudg.RSafe R j :=
  (CJudg.rSafe_iff R j).2 h.valid.1

end Ref

/-! ## The standard model -/

namespace RAV

open _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- A judgement of the standard model that has its meaning is valid for the RA machine with the
ghost step, `overT 𝔸`. -/
theorem rSafe_overT {𝓔 : CEffAlg (SC.Std.thr 𝔸)} {E : Bool → EqSem (SC.Std.thr 𝔸)}
    {Es : EffSem (SC.Std.model 𝔸)} {j : CJudg (SC.Std.thr 𝔸) 𝓔} (h : j.Sem E Es) :
    CJudg.RSafe (overT 𝔸) j :=
  h.rSafe (overT 𝔸)

end RAV

end SSA.Designated
