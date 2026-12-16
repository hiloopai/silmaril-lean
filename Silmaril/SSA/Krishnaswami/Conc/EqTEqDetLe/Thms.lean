module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDetLe.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqTEqDetLe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- The tree of the choice: `inhale`, and then the tree of the branch. -/
theorem CTm.den_choice (r r' : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.choice r r').den γ =
      Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.inhale (.sum .unit .unit) (choiceFam I γ)))
        (pick (r.den γ) (r'.den γ)) :=
  CTm.proof_den_choice r r' γ

/-- The first segment of the choice: the node `inhale`, and then the first segment of the
branch. -/
theorem CTm.cut_den_choice (r r' : CTm T Γ l .reg) (γ : I.env Γ) :
    Tree.cut ((CTm.choice r r').den γ) =
      Tree.node (R := I.sig.R) (inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ))
        fun b => Tree.cut (pick (r.den γ) (r'.den γ) b) :=
  CTm.proof_cut_den_choice r r' γ

/-- A value of `1 + 1` and the unit part have no names. -/
theorem supp_choice_emp (b : I.ty (.sum .unit .unit)) :
    supp (𝔸 := 𝔸) ((b, (emp : W)) : I.ty (.sum .unit .unit) × W) = ∅ :=
  proof_supp_choice_emp b

/-- Each of the two values, with the state kept and no name made, is an outcome of the `inhale`
of the choice. -/
theorem mem_inhaleSet_choice (γ : I.env Γ) (b : I.ty (.sum .unit .unit)) (w : W) :
    Res.mk (∅ : Finset 𝔸) (b, w) ∈ inhaleSet (choiceFam I γ) w :=
  proof_mem_inhaleSet_choice γ b w

/-- An outcome of the `inhale` of the choice keeps the state. -/
theorem inhaleSet_choice_state (γ : I.env Γ) {b : I.ty (.sum .unit .unit)} {w w' : W}
    {B : Finset 𝔸} (h : Res.mk B (b, w') ∈ inhaleSet (choiceFam I γ) w)
    (hB : Disjoint B (supp w)) : w' = w :=
  proof_inhaleSet_choice_state γ h hB

/-- **The step of the choice.**  In every state the node `inhale` of the choice steps to each of
its two branches; the state is kept and no name is made. -/
theorem Model.step_choice {X : Type} [Nominal 𝔸 X] (γ : I.env Γ)
    (κ : I.ty (.sum .unit .unit) → Tree I.sig.R X) {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node (R := I.sig.R)
      (inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ)) κ))
    (b : I.ty (.sum .unit .unit)) (w : W) :
    I.Mt.Step (Tree.node (R := I.sig.R)
      (inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ)) κ) w ∅ (κ b) w :=
  Model.proof_step_choice γ κ hs b w

/-- **A branch refines the choice.**  The first segment of each branch refines that of the
choice along frames, at any part. -/
theorem refNom_cut_choice (r r' : CTm T Γ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W)
    (b : I.ty (.sum .unit .unit)) :
    I.Mt.RefNom D (Tree.cut (pick (r.den γ) (r'.den γ) b))
      (Tree.cut ((CTm.choice r r').den γ)) h :=
  proof_refNom_cut_choice r r' γ D h b

/-! ## The refinement of the calculus holds of something: `r ≲ r` -/

section Self

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p) {L : LTyR T.parts Γ l}

include hW1 in
/-- The choice of `r` and `r`, and `r`, are two trees of the model before one continuation, and
the two trees agree along frames: the `inhale` of the choice has an outcome and keeps the state,
and its result is not used. -/
theorem agreeAt_choice_self (r : CTm T Γ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice r r) r P :=
  proof_agreeAt_choice_self hW1 r P

include hE hI hW1 hLP in
/-- **`r ≲ r`.**  The ghost choice of a region with itself is equal to the region at the type, if
both are valid: the premise of `teqAt_det` holds of something. -/
theorem teqAt_choice_self {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (hv : CValidReg L (CTm.choice r r) P) (hv' : CValidReg L r P) :
    TEqAt L (CTm.choice r r) r P :=
  (agreeAt_choice_self hW1 r P).teqAt hE hI hW1 hLP hv hv'

end Self

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}

include hE hI hW1 hL

/-- **From the refinement of the calculus to refinement of first segments.**  If the ghost choice
of `r` and `r'` is equal to `r'` at the type, at each part of `P`, and `r'` has `det`, then the
first segment of `r` refines that of `r'` along frames, with the same ends. -/
theorem CRefReg.of_choice {P : CAssn T Γ} {r r' : CTm T Γ l .reg} {L₂ : LTyR T.parts Γ l}
    {δ' : Fx} (hle : TEqAt L (CTm.choice r r') r' P)
    (heff' : CEffReg (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefReg r r' P :=
  CRefReg.proof_of_choice hE hI hW1 hL hle heff' hdet

variable (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)

include hLP

/-- **The rule `det`, with its right side valid in the total mode**, and the refinement of the
calculus as its premise.  The region `r` is valid and not blocked (`nb`); `r'` is deterministic
and not blocked (`det`, `nb`), and valid in the total mode; and `r ≲ r'`: the ghost choice of `r`
and `r'` is equal to `r'` at the type.  Then `r` and `r'` are equal at the type. -/
theorem teqAt_det {P : CAssn T Γ} {r r' : CTm T Γ l .reg} {L₁ L₂ Lt : LTyR T.parts Γ l}
    {δ δ' : Fx} (hle : TEqAt L (CTm.choice r r') r' P)
    (hnb : CEffReg (EffSem.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffReg (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegT Lt r' P) (hv : CValidReg L r P) : TEqAt L r r' P :=
  teqAt_det_total hE hI hW1 hLP hL (CRefReg.of_choice hE hI hW1 hL hle heff' hdet) hnb hδ heff'
    hdet hnb' htot hv hle.valid_right

end Laws

end Ref

end SSA
