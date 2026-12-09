module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs

@[expose] public section

/-! # Descent of the dispatcher step

`elabAt` has no nesting cap: when its fuel runs out at `i` it continues with the fuel loop at
`elabBudget i` (`Elab.Body`). Whether the result depends on the fuel is a property of the step
(`elabDescWith`, `elabCheckedDescWith`), and of the lanes it offers instructions to. The lanes
are open (`Config.lanes`), and some of them re-dispatch constructed instructions (a `tailCall`
as a `call`, `x op= e` as a `binOp`, operands rebuilt by `annotateOmitted`) or catch errors of a
recursive call (`trailingOperand`). So fuel independence is stated against an explicit
condition, on a syntax class `S` with a measure `μ`:

* `AgreeBelow S μ b ei ei'`: the two recursions agree on the members of `S` of measure `< b`;
* `DescendsOn cfg S μ`: at every `i ∈ S`, the plain step only depends on the recursion
  (`ei` and `ec`) at members of `S` of smaller measure; the check-position step may also use
  `ei` at members of measure `≤ μ i` (`check_instruction` elaborates `i` itself and checks it).

`Elab.Total.Thms` proves that, under `DescendsOn` with `2 * μ i + 1 < elabBudget i` on `S`,
`elabAt cfg n i = elabWith cfg i` for every fuel `n`. -/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- The recursions `ei` and `ei'` agree on every member of `S` whose measure is below `b`. -/
def AgreeBelow (S : Instr Loc → Prop) (μ : Instr Loc → Nat) (b : Nat)
    (ei ei' : Instr Loc → ElabM TypedInstr) : Prop :=
  ∀ j, S j → μ j < b → ei j = ei' j

/-- The check-position recursions `ec` and `ec'` agree on every member of `S` whose measure is
below `b`, at every expected type. -/
def AgreeCheckedBelow (S : Instr Loc → Prop) (μ : Instr Loc → Nat) (b : Nat)
    (ec ec' : IValType → Instr Loc → ElabM TypedInstr) : Prop :=
  ∀ j, S j → μ j < b → ∀ t, ec t j = ec' t j

/-- The dispatcher step descends on `S` along `μ`. At every `i ∈ S`:
* the plain step `elabDescWith` only depends on `ei` and `ec` at members of `S` of measure
  `< μ i`;
* the check-position step `elabCheckedDescWith` only depends on `ei` at members of measure
  `≤ μ i` and on `ec` at members of measure `< μ i`. -/
def DescendsOn (cfg : Config) (S : Instr Loc → Prop) (μ : Instr Loc → Nat) : Prop :=
  ∀ i, S i → ∀ ei ei' ec ec',
    (AgreeBelow S μ (μ i) ei ei' → AgreeCheckedBelow S μ (μ i) ec ec' →
      elabDescWith cfg ei ec i = elabDescWith cfg ei' ec' i) ∧
    (AgreeBelow S μ (μ i + 1) ei ei' → AgreeCheckedBelow S μ (μ i) ec ec' →
      ∀ t, elabCheckedDescWith cfg ei ec t i = elabCheckedDescWith cfg ei' ec' t i)

end Silmaril.Wasm.Wax.Full.Elab
