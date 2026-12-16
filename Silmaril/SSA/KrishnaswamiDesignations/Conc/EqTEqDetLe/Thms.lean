module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Flip.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqDetLe.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The first segment of the choice: the node `flip`, and then the first segment of the
branch. -/
theorem CTm.cut_den_choice (r r' : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    Tree.cut ((CTm.choice r r').den γ) =
      Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b) :=
  CTm.proof_cut_den_choice r r' γ

/-- **The step of the choice.**  In every state the node `flip` steps to each of its two
branches; the state is kept and no name is made. -/
theorem Model.step_choice {X : Type} [Nominal 𝔸 X] (κ : I.sig.R I.flipS.ch → Tree I.sig.R X)
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Tree.node (R := I.sig.R) I.flipS.ch κ))
    {b : I.sig.R I.flipS.ch} (hb : b = I.flipS.l ∨ b = I.flipS.r) (w : W) :
    I.Mt.Step (Tree.node (R := I.sig.R) I.flipS.ch κ) w ∅ (κ b) w :=
  Model.proof_step_choice κ hs hb w

/-- **The first branch refines the choice.**  The first segment of `r` refines that of `r ⊕ r'`
along frames, at any part. -/
theorem refNom_cut_choice (r r' : CTm T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut ((CTm.choice r r').den γ)) h :=
  proof_refNom_cut_choice r r' γ D h

/-- **The second branch refines the choice.** -/
theorem refNom_cut_choice' (r r' : CTm T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r'.den γ)) (Tree.cut ((CTm.choice r r').den γ)) h :=
  proof_refNom_cut_choice' r r' γ D h

/-! ## The refinement of the calculus holds of something: `r ≲ r` -/

section Self

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}

include hE hI hW1 in
/-- **`r ≲ r`.**  The choice of a region with itself is equal to the region at the type, if
both are valid (`agreeAt_choice_self`, `SC/Conc/Flip.lean`): the premise of `teqAt_det` holds of
something. -/
theorem teqAt_choice_self {P : CAssn T Γ} {r : CTm T Γ ξ l .reg}
    (hv : CValidReg L (CTm.choice r r) P) (hv' : CValidReg L r P) :
    TEqAt L (CTm.choice r r) r P :=
  (agreeAt_choice_self r P).teqAt hE hI hW1 hv hv'

end Self

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}

include hE hI hW1 hL

/-- **From the refinement of the calculus to refinement of first segments.**  If the choice
of `r` and `r'` is equal to `r'` at the type, at each part of `P`, and `r'` has `det`, then the
first segment of `r` refines that of `r'` along frames, with the same ends. -/
theorem _root_.SSA.Designated.SC.CRefReg.of_choice {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg}
    {L₂ : LTyR T.parts Γ l}
    {δ' : Fx} (hle : TEqAt L (CTm.choice r r') r' P)
    (heff' : CEffReg (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefReg r r' P :=
  _root_.SSA.Designated.SC.CRefReg.proof_of_choice hE hI hW1 hL hle heff' hdet

/-- **The rule `det`, with its right side valid in the total mode**, and the refinement of the
calculus as its premise.  The region `r` is valid and not blocked (`nb`); `r'` is deterministic
and not blocked (`det`, `nb`), and valid in the total mode; and `r ≲ r'`: the choice of `r`
and `r'` is equal to `r'` at the type.  Then `r` and `r'` are equal at the type. -/
theorem teqAt_det {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {L₁ L₂ Lt : LTyR T.parts Γ l}
    {δ δ' : Fx} (hle : TEqAt L (CTm.choice r r') r' P)
    (hnb : CEffReg (EffSem.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffReg (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegT Lt r' P) (hv : CValidReg L r P) : TEqAt L r r' P :=
  teqAt_det_total hE hI hW1 hL (CRefReg.of_choice hE hI hW1 hL hle heff' hdet) hnb hδ heff'
    hdet hnb' htot hv hle.valid_right

/-- **Equality at a type has what the rule `det` asks** (`EqSem.DetSound`, `SC/Conc/EqUnif.lean`).
-/
theorem _root_.SSA.Designated.SC.EqSem.ofTEq_detSound :
    (EqSem.ofTEq T hE hI hW1).DetSound (EffSem.std hE hI hW1 hL) :=
  fun hv hnb hδ htot heff' hdet hnb' hle =>
    (ceqReg_ofTEq_iff hE hI hW1).2
      (teqAt_det hE hI hW1 hL ((ceqReg_ofTEq_iff hE hI hW1).1 hle) hnb hδ heff' hdet hnb' htot hv)

end Laws

end Ref

end SSA.Designated
