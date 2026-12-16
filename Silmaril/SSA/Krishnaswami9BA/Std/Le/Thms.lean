module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Le.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Assn.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.Le

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Le.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Refinement as notation, at the standard signature (notes/concurrent/equations.md 4.11)

* `Std.flipEmp`: the specification of `flip` of the standard model is `{emp} flip() {emp}`
  (`Specs.FlipEmp`, `Conc/Le.lean`).
* `Std.choiceRules`: at the standard signature, with the heap equations `Std.ax` as axioms and
  any effect algebra, a set of rules that has the rules named has what the order laws of
  `Conc/Le.lean` use (`ChoiceRules`): the specification of `flip` is as they ask, the heap
  equations are closed under substitution, and three of them are `flip-discard`, `flip-swap` and
  `flip-assoc`.  `Std.choiceRules_all`: so does the set of all the rules, at each flag.

So at the standard signature `≤` is reflexive and transitive, two `≤` give `=`, `=` gives both
`≤`, and `⊕` is the join: `CDerOn.le_refl`, `le_trans`, `le_antisymm`, `le_of_eq`, `ge_of_eq`,
`le_choice_left`, `le_choice_right`, `choice_le` at `Std.choiceRules`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The specification of `flip` is `{emp} flip() {emp}`.** -/
theorem flipEmp : (specsD16 𝔸).FlipEmp (thrD16 𝔸) :=
  proof_flipEmp

variable {𝓔 : CEffAlg9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop} {b : Bool}

/-- **At the standard signature a set of rules with the rules named has what the order laws
use.** -/
theorem choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    ChoiceRules (specsD16 𝔸) 𝓔 (ax9BA 𝔸) R b :=
  proof_choiceRules conseq op case fresh refl symm trans eqConseq congOp congCase sumEta law

/-- The set of all the rules has what the order laws use, at each flag. -/
theorem choiceRules_all (b : Bool) :
    ChoiceRules (specsD16 𝔸) 𝓔 (ax9BA 𝔸) (fun _ _ => True) b :=
  choiceRules trivial trivial trivial (fun _ _ => trivial) trivial trivial trivial trivial trivial
    trivial trivial trivial

end Std

end SSA
