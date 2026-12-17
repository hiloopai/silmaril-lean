module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Std.Le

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

theorem choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    V029ee33c.Ref.ChoiceRules (specs 𝔸).lift 𝓔 (ax 𝔸) R b :=
  proof_choiceRules conseq op case fresh refl symm trans eqConseq congOp congCase sumEta law

theorem choiceRules_all (b : Bool) :
    V029ee33c.Ref.ChoiceRules (specs 𝔸).lift 𝓔 (ax 𝔸) (fun _ _ => True) b :=
  choiceRules trivial trivial trivial (fun _ _ => trivial) trivial trivial trivial trivial trivial
    trivial trivial trivial

end SSA.V029ee33c.SC.Std
