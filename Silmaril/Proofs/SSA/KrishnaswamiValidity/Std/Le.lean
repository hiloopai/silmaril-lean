module

public import Silmaril.SSA.Krishnaswami9BA.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Le.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {𝓔 : Graded.CEffAlg (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop} {b : Bool}

theorem Graded.proof_choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    Graded.ChoiceRules (specsD16 𝔸) 𝓔 (ax9BA 𝔸) R b where
  conseq := conseq
  op := op
  case := case
  fresh := fresh
  lawSubst _ _ := Graded.CLaw.substClosed ax_substClosed9BA
  refl := refl
  symm := symm
  trans := trans
  eqConseq := eqConseq
  congOp := congOp
  congCase := congCase
  sumEta := sumEta
  law := law
  spec := flipEmp
  discard _ r _ := ax9BA.flipDiscard r
  swap _ r r' _ := ax9BA.flipSwap r r'
  assoc _ r₁ r₂ r₃ _ := ax9BA.flipAssoc r₁ r₂ r₃

end Std

end SSA
