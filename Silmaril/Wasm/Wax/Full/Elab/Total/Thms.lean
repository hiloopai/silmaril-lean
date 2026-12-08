module

public import Silmaril.Wasm.Wax.Full.Elab.Total.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Elab.Total

@[expose] public section

/-! # The dispatcher without a nesting cap

Production `elabWith` is `elabAt cfg dispatchFuel`, and `elabAt` continues at the fuel loop's
syntax-derived budget (`elabBudget i = 4 * nestDepth i + 2`) when its fuel runs out
(`Elab.Body`). Nothing here assumes a bound on nesting depth.

**Induction along a syntax class** (the interface for a family of instructions). Given a class
`S` with a measure `μ ≤ 2 * nestDepth`, a property `R` of the elaboration of each member and a
property `RC` of its check-position elaboration, it suffices to establish them for **one step**
(`elabDescWith`, `elabCheckedDescWith`) with **any** recursion `ei`, `ec` that has them on the
members of smaller measure (in check position, `ei` also at the same measure, since
`check_instruction` elaborates the instruction itself):
* `elabAt_induction`: then they hold for `elabAt cfg n` at **every** fuel `n`, including `0`;
* `elabWith_induction`: and for production `elabWith` and `elabCheckedWith`;
* `elabFuel_induction`: and for the fuel loop above twice the measure.
`R` and `RC` may carry preconditions on the state, so only the members' **own** elaborations are
involved, not lanes on other inputs. A family proved at `elabAt cfg (n + 1)` for
`depth ≤ n` moves here by stating its step lemmas for an arbitrary recursion.

**Fuel independence** (`DescendsOn`, an extensional form): where the step only depends on the
recursion at smaller members,
* `elabAt_eq_elabWith`: `elabAt cfg n i = elabWith cfg i` for every `n`;
* `elabCheckedAt_eq_elabCheckedWith`, `elabFuel_eq_elabWith` (any fuel above `2 * μ i`);
* `elabWith_unfold`, `elabCheckedWith_unfold`: production is a fixed point of the step.

**Not proved:** `DescendsOn` for the production `Registry.configWith` on all instructions. The
lanes are open and some re-dispatch constructed instructions or catch errors of a recursive call
(see `Elab.Total.Defs`); a lane that recursed on ever larger instructions would make any
syntax-derived budget fall short, and the fuel loop would then report
`instructions nested too deeply`. -/

namespace Silmaril.Wasm.Wax.Full.Elab

theorem elabFuel_induction {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    {R : Instr Loc → ElabM TypedInstr → Prop}
    {RC : Instr Loc → IValType → ElabM TypedInstr → Prop}
    (hstep : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j < μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      R i (elabDescWith cfg ei ec i))
    (hstepC : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j ≤ μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      ∀ t, RC i t (elabCheckedDescWith cfg ei ec t i)) :
    ∀ n i, S i → (2 * μ i < n → R i (elabFuel cfg n i)) ∧
      (2 * μ i + 1 < n → ∀ t, RC i t (elabCheckedFuel cfg n t i)) :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabFuel_induction hstep hstepC

theorem elabAt_induction {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    {R : Instr Loc → ElabM TypedInstr → Prop}
    {RC : Instr Loc → IValType → ElabM TypedInstr → Prop}
    (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    (hstep : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j < μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      R i (elabDescWith cfg ei ec i))
    (hstepC : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j ≤ μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      ∀ t, RC i t (elabCheckedDescWith cfg ei ec t i)) :
    ∀ n i, S i → R i (elabAt cfg n i) ∧ ∀ t, RC i t (elabCheckedAt cfg n t i) :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabAt_induction hb hstep hstepC

theorem elabWith_induction {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    {R : Instr Loc → ElabM TypedInstr → Prop}
    {RC : Instr Loc → IValType → ElabM TypedInstr → Prop}
    (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    (hstep : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j < μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      R i (elabDescWith cfg ei ec i))
    (hstepC : ∀ i, S i → ∀ ei ec,
      (∀ j, S j → μ j ≤ μ i → R j (ei j)) → (∀ j, S j → μ j < μ i → ∀ t, RC j t (ec t j)) →
      ∀ t, RC i t (elabCheckedDescWith cfg ei ec t i))
    {i : Instr Loc} (hi : S i) :
    R i (elabWith cfg i) ∧ ∀ t, RC i t (elabCheckedWith cfg t i) :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabWith_induction hb hstep hstepC hi

theorem elabAt_eq_elabWith {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) (n : Nat) : elabAt cfg n i = elabWith cfg i :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabAt_eq_elabWith hD hb hi n

theorem elabCheckedAt_eq_elabCheckedWith {cfg : Config} {S : Instr Loc → Prop}
    {μ : Instr Loc → Nat} (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) (n : Nat) (t : IValType) :
    elabCheckedAt cfg n t i = elabCheckedWith cfg t i :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabCheckedAt_eq_elabCheckedWith hD hb hi n t

theorem elabFuel_eq_elabWith {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) {n : Nat} (hn : 2 * μ i < n) :
    elabFuel cfg n i = elabWith cfg i :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabFuel_eq_elabWith hD hb hi hn

theorem elabWith_unfold {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) :
    elabWith cfg i = elabDescWith cfg (elabWith cfg) (elabCheckedWith cfg) i :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabWith_unfold hD hb hi

theorem elabCheckedWith_unfold {cfg : Config} {S : Instr Loc → Prop} {μ : Instr Loc → Nat}
    (hD : DescendsOn cfg S μ) (hb : ∀ i, S i → μ i ≤ 2 * nestDepth i)
    {i : Instr Loc} (hi : S i) (t : IValType) :
    elabCheckedWith cfg t i =
      elabCheckedDescWith cfg (elabWith cfg) (elabCheckedWith cfg) t i :=
  Proofs.Wasm.Wax.Full.Elab.Total.elabCheckedWith_unfold hD hb hi t

/-- The exhausted-fuel equation: at fuel `0`, the fuel loop at the syntax-derived budget. -/
theorem elabAt_zero (cfg : Config) (i : Instr Loc) :
    elabAt cfg 0 i = elabFuel cfg (elabBudget i) i := rfl

/-- The step equation, unchanged. -/
theorem elabAt_succ (cfg : Config) (n : Nat) (i : Instr Loc) :
    elabAt cfg (n + 1) i = elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) i := rfl

theorem elabCheckedAt_zero (cfg : Config) (t : IValType) (i : Instr Loc) :
    elabCheckedAt cfg 0 t i = elabCheckedFuel cfg (elabBudget i) t i := rfl

theorem elabCheckedAt_succ (cfg : Config) (n : Nat) (t : IValType) (i : Instr Loc) :
    elabCheckedAt cfg (n + 1) t i =
      elabCheckedDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) t i := rfl

/-- Production elaboration is the dispatcher from `dispatchFuel`, unchanged. -/
theorem elabWith_eq (cfg : Config) (i : Instr Loc) : elabWith cfg i = elabAt cfg dispatchFuel i :=
  rfl

end Silmaril.Wasm.Wax.Full.Elab
