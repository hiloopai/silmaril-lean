module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Flat.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatExample

/-! # Regression: a checked flat table with a reachable join and two equal-payload exits

`table l sw` (`FlatExample.Defs`) is a captured flat CFG. Its entry row `0`
classifies `test(a)` to rows `1` and `2`, which both jump to the join row `3`
(`rows`). Row `3` returns its packet at exit `0` or `1` (swapped when `sw`),
and both exits have payload type `()`.

- `checked`, `rows`: the global rank check accepts the table. Row `3` has two
  reachable predecessors;
- `term`: the checked compiler emits the packed LetCase term `flatTerm l sw`;
- **`flat_native`**: `l ≤ l'` gives native ordered replay `ExitLe` between the
  original flat regions. It is one operand step in the left arm of the packed
  structured encoding (`CodeLe`), carried back by the native flat replay
  (`Table.exitLe_of_codeLe`);
- `exitLe_iff_written`: native `ExitLe` between two flat tables is `ExitLe`
  between the structured two-exit codes `written` of `MultiExitExample`. Both
  are inclusion of the same test-model runs (`run`);
- **`flat_strict`**: `lo < hi` on the live exit's request is natively derivable
  and natively valid one way only, at the original flat interface;
- **`flat_swap_not`** / `flat_swap_valid_not`: swapping the two
  equal-payload exits in the join row is neither natively derivable nor
  natively valid, for any labels;
- `flat_swap_trace_not`: the one fixed `JT`, `MT`, `traceHomPreorder` already
  refutes the swap.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatExample

open LetIter.Semantics.Categorical (ofTypeModel)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory trun)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open MultiExitExample (exits twoExit_strict twoExit_swap_not)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R
local notation "flat" l:max sw:max => Positional.Capture.Table.toSSA (table l sw) 0 entryArg
local notation "flatTyped" l:max sw:max => Positional.Capture.Table.toSSA_hasType (table l sw) 0 entryArg

theorem checked (l : Lv) (sw : Bool) : (table l sw).check = true := checked_proof l sw

/-- Row `3` is a join of rows `1` and `2`, both reachable from row `0`. -/
theorem rows (l : Lv) (sw : Bool) :
    (List.finRange 4).map (table l sw).localTargets = [[1, 2], [3], [3], []] := by
  cases l <;> cases sw <;> rfl

theorem term (l : Lv) (sw : Bool) : ((table l sw).toLetCase (checked l sw) 0 entryArg).1 = flatTerm l sw :=
  term_proof l sw

/-- The flat table has the runs of the structured two-exit code. -/
theorem run (l : Lv) (sw : Bool) (δ) (ρ) : trun δ (dFlat l sw) ρ = trun δ (dWritten l sw) ρ :=
  run_proof l sw δ ρ

/-- **The live exit's label law, natively at the original flat interface.** -/
theorem flat_native {l l' : Lv} (h : l ≤ l') : ExitLe Δa exits (flat l false) (flat l' false) :=
  native_proof h

theorem exitLe_iff_written (l l' : Lv) (sw sw' : Bool) :
    ExitLe Δa exits (flat l sw) (flat l' sw') ↔ ExitLe Δa exits (written l sw).toSSA (written l' sw').toSSA :=
  exitLe_iff_written_proof l l' sw sw'

/-- **Strict request refinement in the live exit of the flat join**, natively
derivable and valid one way only. -/
theorem flat_strict :
    (ExitLe Δa exits (flat .lo false) (flat .hi false) ∧ ¬ ExitLe Δa exits (flat .hi false) (flat .lo false)) ∧
      (Valid (flatTyped .lo false) (flatTyped .hi false) ∧ ¬ Valid (flatTyped .hi false) (flatTyped .lo false)) :=
  have h := (exitLe_iff_written .hi .lo false false).not.mpr twoExit_strict.1.2
  ⟨⟨flat_native rfl, h⟩, ⟨((table .lo false).exitLe_iff_valid _ (checked _ _) (checked _ _) _ _ _ _).mp
      (flat_native rfl),
    fun hv => h (((table .hi false).exitLe_iff_valid _ (checked _ _) (checked _ _) _ _ _ _).mpr hv)⟩⟩

/-- **Swapping the two equal-payload exits of the join row is not native
ordered replay**, for any labels. -/
theorem flat_swap_not (l l' : Lv) : ¬ ExitLe Δa exits (flat l false) (flat l' true) :=
  (exitLe_iff_written l l' false true).not.mpr (twoExit_swap_not l l')

theorem flat_swap_valid_not (l l' : Lv) : ¬ Valid (flatTyped l false) (flatTyped l' true) :=
  fun hv => flat_swap_not l l'
    (((table l false).exitLe_iff_valid _ (checked _ _) (checked _ _) _ _ _ _).mpr hv)

/-- The one fixed `JT`, `MT`, `traceHomPreorder` refutes the swap. -/
theorem flat_swap_trace_not (l l' : Lv) :
    ¬ FixedInterpretationValidity TEff.pure R (CategoryTheory.Kleisli.Adjunction.toKleisli (CategoryTheory.ofTypeMonad (CObs Unit Sig)))
      (ofTypeModel (CVal Unit Sig)) (fun X Y => traceHomPreorder X Y) (flatTyped l false) (flatTyped l' true) :=
  fun hv => flat_swap_not l l'
    (((table l false).exitLe_iff_traceValid _ (checked _ _) (checked _ _) _ _ _ _).mpr hv)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatExample
