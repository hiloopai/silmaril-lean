module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqTEqDetLe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-! ## The refinement of the calculus holds of something: `r ≲ r` -/

section Self

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}

include hW1 in
/-- The choice of `r` and `r`, and `r`, are two trees of the model before one continuation, and
the two trees agree along frames: the `inhale` of the choice has an outcome and keeps the state,
and its result is not used. -/
theorem agreeAt_choice_selfRev (r : CTm T Γ l .reg) (P : CAssn T Γ) :
    AgreeAtRev (CTm.choice r r) r P :=
  proof_agreeAt_choice_selfRev hW1 r P

include hE hI hW1 in
/-- **`r ≲ r`.**  The ghost choice of a region with itself is equal to the region at the type, if
both are valid: the premise of `teqAt_det` holds of something. -/
theorem teqAt_choice_selfRev {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (hv : CValidRegRev L (CTm.choice r r) P) (hv' : CValidRegRev L r P) :
    TEqAtRev L (CTm.choice r r) r P :=
  (agreeAt_choice_selfRev hW1 r P).teqAt hE hI hW1 hv hv'

end Self

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}

include hE hI hW1 hL

/-- **From the refinement of the calculus to refinement of first segments.**  If the ghost choice
of `r` and `r'` is equal to `r'` at the type, at each part of `P`, and `r'` has `det`, then the
first segment of `r` refines that of `r'` along frames, with the same ends. -/
theorem CRefReg.of_choiceRev {P : CAssn T Γ} {r r' : CTm T Γ l .reg} {L₂ : LTyR T.parts Γ l}
    {δ' : Fx} (hle : TEqAtRev L (CTm.choice r r') r' P)
    (heff' : CEffRegRev (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefReg r r' P :=
  CRefReg.proof_of_choiceRev hE hI hW1 hL hle heff' hdet

/-- **The rule `det`, with its right side valid in the total mode**, and the refinement of the
calculus as its premise.  The region `r` is valid and not blocked (`nb`); `r'` is deterministic
and not blocked (`det`, `nb`), and valid in the total mode; and `r ≲ r'`: the ghost choice of `r`
and `r'` is equal to `r'` at the type.  Then `r` and `r'` are equal at the type. -/
theorem teqAt_detRev {P : CAssn T Γ} {r r' : CTm T Γ l .reg} {L₁ L₂ Lt : LTyR T.parts Γ l}
    {δ δ' : Fx} (hle : TEqAtRev L (CTm.choice r r') r' P)
    (hnb : CEffRegRev (EffSem.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffRegRev (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegTRev Lt r' P) (hv : CValidRegRev L r P) : TEqAtRev L r r' P :=
  teqAt_det_totalRev hE hI hW1 hL (CRefReg.of_choiceRev hE hI hW1 hL hle heff' hdet) hnb hδ heff'
    hdet hnb' htot hv hle.valid_right

/-- **Equality at a type has what the rule `det` asks** (`EqSem.DetSound`, `Conc/EqUnif.lean`). -/
theorem EqSemRev.ofTEq_detSound :
    (EqSemRev.ofTEq T hE hI hW1).DetSound (EffSem.std hE hI hW1 hL) :=
  fun hv hnb hδ htot heff' hdet hnb' hle =>
    (ceqReg_ofTEq_iffRev hE hI hW1).2
      (teqAt_detRev hE hI hW1 hL ((ceqReg_ofTEq_iffRev hE hI hW1).1 hle) hnb hδ heff' hdet hnb' htot hv)

end Laws

end Ref

end SSA
