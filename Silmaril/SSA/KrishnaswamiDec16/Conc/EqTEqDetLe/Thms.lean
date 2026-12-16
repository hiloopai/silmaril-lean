module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Flip.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqDetLe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- The first segment of the choice: the node `flip`, and then the first segment of the
branch. -/
theorem CTmD16.cut_den_choice (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    Tree.cut ((CTmD16.choice r r').den γ) =
      Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b) :=
  CTmD16.proof_cut_den_choice r r' γ

/-- **The step of the choice.**  In every state the node `flip` steps to each of its two
branches; the state is kept and no name is made. -/
theorem ModelD16.step_choice {X : Type} [Nominal 𝔸 X] (κ : I.sig.R I.flipS.ch → Tree I.sig.R X)
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Tree.node (R := I.sig.R) I.flipS.ch κ))
    {b : I.sig.R I.flipS.ch} (hb : b = I.flipS.l ∨ b = I.flipS.r) (w : W) :
    I.Mt.Step (Tree.node (R := I.sig.R) I.flipS.ch κ) w ∅ (κ b) w :=
  ModelD16.proof_step_choice κ hs hb w

/-- **The first branch refines the choice.**  The first segment of `r` refines that of `r ⊕ r'`
along frames, at any part. -/
theorem refNom_cut_choiceD16 (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut ((CTmD16.choice r r').den γ)) h :=
  proof_refNom_cut_choiceD16 r r' γ D h

/-- **The second branch refines the choice.** -/
theorem refNom_cut_choice' (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r'.den γ)) (Tree.cut ((CTmD16.choice r r').den γ)) h :=
  proof_refNom_cut_choice' r r' γ D h

/-! ## The refinement of the calculus holds of something: `r ≲ r` -/

section Self

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}

include hE hI hW1 in
/-- **`r ≲ r`.**  The choice of a region with itself is equal to the region at the type, if
both are valid (`agreeAt_choice_self`, `Conc/Flip.lean`): the premise of `teqAt_det` holds of
something. -/
theorem teqAt_choice_selfD16 {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg}
    (hv : CValidRegD16 L (CTmD16.choice r r) P) (hv' : CValidRegD16 L r P) :
    TEqAtD16 L (CTmD16.choice r r) r P :=
  (agreeAt_choice_selfD16 r P).teqAt hE hI hW1 hv hv'

end Self

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}

include hE hI hW1 hL

/-- **From the refinement of the calculus to refinement of first segments.**  If the choice
of `r` and `r'` is equal to `r'` at the type, at each part of `P`, and `r'` has `det`, then the
first segment of `r` refines that of `r'` along frames, with the same ends. -/
theorem CRefRegD16.of_choice {P : CAssnD16 T Γ} {r r' : CTmD16 T Γ l .reg} {L₂ : LTyRD16 T.parts Γ l}
    {δ' : Fx} (hle : TEqAtD16 L (CTmD16.choice r r') r' P)
    (heff' : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefRegD16 r r' P :=
  CRefRegD16.proof_of_choice hE hI hW1 hL hle heff' hdet

/-- **The rule `det`, with its right side valid in the total mode**, and the refinement of the
calculus as its premise.  The region `r` is valid and not blocked (`nb`); `r'` is deterministic
and not blocked (`det`, `nb`), and valid in the total mode; and `r ≲ r'`: the choice of `r`
and `r'` is equal to `r'` at the type.  Then `r` and `r'` are equal at the type. -/
theorem teqAt_detD16 {P : CAssnD16 T Γ} {r r' : CTmD16 T Γ l .reg} {L₁ L₂ Lt : LTyRD16 T.parts Γ l}
    {δ δ' : Fx} (hle : TEqAtD16 L (CTmD16.choice r r') r' P)
    (hnb : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegTD16 Lt r' P) (hv : CValidRegD16 L r P) : TEqAtD16 L r r' P :=
  teqAt_det_totalD16 hE hI hW1 hL (CRefRegD16.of_choice hE hI hW1 hL hle heff' hdet) hnb hδ heff'
    hdet hnb' htot hv hle.valid_right

/-- **Equality at a type has what the rule `det` asks** (`EqSem.DetSound`, `Conc/EqUnif.lean`). -/
theorem EqSemD16.ofTEq_detSound :
    (EqSemD16.ofTEq T hE hI hW1).DetSound (EffSemD16.std hE hI hW1 hL) :=
  fun hv hnb hδ htot heff' hdet hnb' hle =>
    (ceqReg_ofTEq_iffD16 hE hI hW1).2
      (teqAt_detD16 hE hI hW1 hL ((ceqReg_ofTEq_iffD16 hE hI hW1).1 hle) hnb hδ heff' hdet hnb' htot hv)

end Laws

end Ref

end SSA
