module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.Le

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Le.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {𝓔 : Ref.CEffAlg (thr 𝔸)} {R : Bool → CRuleD16 → Prop} {b : Bool}

/-- **At the standard signature a set of rules with the rules named has what the order laws
use.** -/
theorem choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    ChoiceRules (specs 𝔸).lift 𝓔 (ax 𝔸) R b :=
  proof_choiceRules conseq op case fresh refl symm trans eqConseq congOp congCase sumEta law

end SC.Std

end SSA.Vff77e904
