module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/Le.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {𝓔 : CEffAlg (thr 𝔸)} {R : Bool → CRule → Prop} {b : Bool}

theorem proof_choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    V029ee33c.Ref.ChoiceRules (specs 𝔸).lift 𝓔 (ax 𝔸) R b where
  conseq := conseq
  op := op
  case := case
  fresh := fresh
  lawSubst _ _ := Vff77e904.Ref.CLaw.substClosed ax_substClosed
  refl := refl
  symm := symm
  trans := trans
  eqConseq := eqConseq
  congOp := congOp
  congCase := congCase
  sumEta := sumEta
  law := law
  spec := Specified.Ref.Specs.FlipEmp.lift flipEmp
  discard _ r _ := ax.flipDiscard r
  swap _ r r' _ := ax.flipSwap r r'
  assoc _ r₁ r₂ r₃ _ := ax.flipAssoc r₁ r₂ r₃

end SSA.V029ee33c.SC.Std
