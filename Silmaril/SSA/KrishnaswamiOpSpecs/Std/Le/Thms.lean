module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Std.Le

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Le.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Designated.SC.Std

open _root_.SSA.Specified.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {𝓔 : CEffAlg (thr 𝔸)} {R : Bool → CRuleD16 → Prop} {b : Bool}

/-- **At the standard signature a set of rules with the rules named has what the order laws
use.** -/
theorem choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    ChoiceRules (specs 𝔸).lift 𝓔 (ax 𝔸) R b :=
  proof_choiceRules conseq op case fresh refl symm trans eqConseq congOp congCase sumEta law

/-- The set of all the rules has what the order laws use, at each flag. -/
theorem choiceRules_all (b : Bool) :
    ChoiceRules (specs 𝔸).lift 𝓔 (ax 𝔸) (fun _ _ => True) b :=
  choiceRules trivial trivial trivial (fun _ _ => trivial) trivial trivial trivial trivial trivial
    trivial trivial trivial

end SC.Std

end SSA.Specified
