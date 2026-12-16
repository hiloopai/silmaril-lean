module

public import Silmaril.SSA.KrishnaswamiValidity.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.Le

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Le.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The specification of `flip` is `{emp} flip() {emp}`.** -/
theorem flipEmp : (specs 𝔸).FlipEmp (thr 𝔸) :=
  proof_flipEmp

variable {𝓔 : CEffAlg (thr 𝔸)} {R : Bool → CRuleD16 → Prop} {b : Bool}

/-- **At the standard signature a set of rules with the rules named has what the order laws
use.** -/
theorem choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    ChoiceRules (specs 𝔸) 𝓔 (ax 𝔸) R b :=
  proof_choiceRules conseq op case fresh refl symm trans eqConseq congOp congCase sumEta law

/-- The set of all the rules has what the order laws use, at each flag. -/
theorem choiceRules_all (b : Bool) :
    ChoiceRules (specs 𝔸) 𝓔 (ax 𝔸) (fun _ _ => True) b :=
  choiceRules trivial trivial trivial (fun _ _ => trivial) trivial trivial trivial trivial trivial
    trivial trivial trivial

end SC.Std

end SSA.Designated
