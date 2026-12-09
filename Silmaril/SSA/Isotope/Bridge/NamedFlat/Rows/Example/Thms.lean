module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Example
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Example.Runs

/-! # Regression: RTL blocks that read a capture

Two written RTL tables exit with a captured register read *inside the
block*. They are checked as follows:
- `readRA_elaborate_none`: the default elaborator rejects them.
- `readRA_elaborateCaptures'`, `readRB_elaborateCaptures'`: the
  capture-exposing elaborator accepts them, with the capture at row
  slot `1`.
- `readRA_readOnly'`, `readRB_readOnly'`: nothing writes the capture and
  no block parameter is it (`ReadOnly`), by evaluation.
- One-request blocks, by `rfl`.

`readRA_readRB_iff` instantiates the block-read compiled validity iff on
them.

**Proved without assuming validity** (`read_choiceObs`): for every total
choice, every valuation of the capture and any stores holding it, the
actual mutable RTL runs have equal typed weak observations. The proof:
1. lowers each run to the capture-exposing elaboration
   (`choiceRun_eq_captures`);
2. specializes the valuation (#7975), so each block exits with a constant;
3. computes the compiled loop bodies;
4. relates the two loops by Elgot uniformity, forgetting the block.

`read_valid`: the compiled regions are therefore valid, derived through
the block-read iff.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RowsExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem readRA_elaborate_none' : elaborate readRA [N 9] ![N 7] = none := readRA_elaborate_none
theorem readRA_elaborateCaptures' : elaborateCaptures readRA [N 9] ![N 7] = some readA := readRA_elaborateCaptures
theorem readRB_elaborateCaptures' : elaborateCaptures readRB [N 9] ![N 7] = some readB := readRB_elaborateCaptures
theorem readRA_readOnly' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) readRA := readRA_readOnly
theorem readRB_readOnly' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) readRB := readRB_readOnly

/-- The block-read compiled validity iff on the two tables. -/
theorem readRA_readRB_iff :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase readAW.typed)
        (LambdaSSA.FiniteCFG.HasType.erase readBW.typed) ↔
      ∀ ch, ChoiceTotal false ch → ∀ ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) readCtx,
        ∀ store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)),
          (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) →
          (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) →
          choiceObs false ch readRA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) =
            choiceObs false ch readRB [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) :=
  compiledRegionValidity_iff_choiceObs_blockRead poll_visible readRA readRB [N 9] ![N 7]
    (fun a b _ => Subsingleton.elim a b) readRA_elaborateCaptures readRB_elaborateCaptures readRA_readOnly
    readRB_readOnly rfl rfl readAW readBW _ _ (fun i => by fin_cases i; exact .coprod .unit .unit)
    (fun _ => .unit) (fun _ => .unit) (i := 0) (a := .unit) rfl (by decide) rfl .unit
    (i' := 0) (a' := .unit) rfl (by decide) rfl .unit

/-- **All-valuation equality of the actual RTL runs.** -/
theorem read_choiceObs (ch : LetCase.Structural.Finite.Stop.PureAtom.Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) readCtx)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch readRA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) =
      choiceObs false ch readRB [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) :=
  read_choiceObs_proof ch htot ρ store store' hs hs'

/-- **Compiled region validity of the block-read tables.** -/
theorem read_valid :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase readAW.typed)
      (LambdaSSA.FiniteCFG.HasType.erase readBW.typed) :=
  readRA_readRB_iff.mpr read_choiceObs

end Silmaril.Isotope.Bridge.NamedFlat.RowsExample
