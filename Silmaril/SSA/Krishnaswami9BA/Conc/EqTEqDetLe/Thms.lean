module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDet.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Flip.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqTEqDetLe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The first segment of the choice: the node `flip`, and then the first segment of the
branch. -/
theorem CTm9BA.cut_den_choice (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    Tree.cut ((CTm9BA.choice r r').den γ) =
      Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b) :=
  CTm9BA.proof_cut_den_choice r r' γ

/-- **The first branch refines the choice.**  The first segment of `r` refines that of `r ⊕ r'`
along frames, at any part. -/
theorem refNom_cut_choice9BA (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut ((CTm9BA.choice r r').den γ)) h :=
  proof_refNom_cut_choice9BA r r' γ D h

/-- **The second branch refines the choice.** -/
theorem refNom_cut_choice'9BA (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r'.den γ)) (Tree.cut ((CTm9BA.choice r r').den γ)) h :=
  proof_refNom_cut_choice'9BA r r' γ D h

/-! ## The refinement of the calculus holds of something: `r ≲ r` -/

section Self

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}

include hE hI hW1 in
/-- **`r ≲ r`.**  The choice of a region with itself is equal to the region at the type, if
both are valid (`agreeAt_choice_self`, `Conc/Flip.lean`): the premise of `teqAt_det` holds of
something. -/
theorem teqAt_choice_self9BA {P : CAssnD16 T Γ} {r : CTm9BA T Γ ξ l .reg}
    (hv : CValidReg9BA L (CTm9BA.choice r r) P) (hv' : CValidReg9BA L r P) :
    TEqAt9BA L (CTm9BA.choice r r) r P :=
  (agreeAt_choice_self9BA r P).teqAt hE hI hW1 hv hv'

end Self

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}

include hE hI hW1 hL

/-- **From the refinement of the calculus to refinement of first segments.**  If the choice
of `r` and `r'` is equal to `r'` at the type, at each part of `P`, and `r'` has `det`, then the
first segment of `r` refines that of `r'` along frames, with the same ends. -/
theorem CRefReg9BA.of_choice {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {L₂ : LTyRD16 T.parts Γ l}
    {δ' : Fx} (hle : TEqAt9BA L (CTm9BA.choice r r') r' P)
    (heff' : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefReg9BA r r' P :=
  CRefReg9BA.proof_of_choice hE hI hW1 hL hle heff' hdet

/-- **The rule `det`, with its right side valid in the total mode**, and the refinement of the
calculus as its premise.  The region `r` is valid and not blocked (`nb`); `r'` is deterministic
and not blocked (`det`, `nb`), and valid in the total mode; and `r ≲ r'`: the choice of `r`
and `r'` is equal to `r'` at the type.  Then `r` and `r'` are equal at the type. -/
theorem teqAt_det9BA {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {L₁ L₂ Lt : LTyRD16 T.parts Γ l}
    {δ δ' : Fx} (hle : TEqAt9BA L (CTm9BA.choice r r') r' P)
    (hnb : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegT9BA Lt r' P) (hv : CValidReg9BA L r P) : TEqAt9BA L r r' P :=
  teqAt_det_total9BA hE hI hW1 hL (CRefReg9BA.of_choice hE hI hW1 hL hle heff' hdet) hnb hδ heff'
    hdet hnb' htot hv hle.valid_right

/-- **Equality at a type has what the rule `det` asks** (`EqSem.DetSound`, `Conc/EqUnif.lean`). -/
theorem EqSemD16.ofTEq_detSound9BA :
    (EqSemD16.ofTEq T hE hI hW1).DetSound9BA (EffSemD16.std hE hI hW1 hL) :=
  fun hv hnb hδ htot heff' hdet hnb' hle =>
    (ceqReg_ofTEq_iff9BA hE hI hW1).2
      (teqAt_det9BA hE hI hW1 hL ((ceqReg_ofTEq_iff9BA hE hI hW1).1 hle) hnb hδ heff' hdet hnb' htot hv)

end Laws

end Ref

end SSA
