module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReachExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReach.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReachExample

/-! # Regression: a reachable-ranked flat table with a join and a dead cycle

`graph l sw` (`FlatReachExample.Defs`) is a typed `FiniteCFG` over the request
signature. Rows `1` (with two `let`s) and `2` jump to the join row `0`, which
returns at exit `0` or `1` (swapped when `sw`). Both exits have payload `()`.
Rows `3` and `4` form an unreachable cycle.

- **`checked`, `global_rejects`**: the reachable-only check `entryCheck`
  accepts every instance, but the global rank check rejects it (the dead
  cycle);
- `term`: `compileReachable` emits `flatTerm l sw`;
- **`agree`**: the original flat CFG is natively the decoded compiled code
  (`FlatLetCase.compileReachable_unpack`). The dead cycle is discarded natively;
- `exitLe_iff_written`: native `ExitLe` between two such tables is `ExitLe`
  between the structured two-exit codes of `MultiExitExample`;
- **`flat_strict`**: `lo < hi` on the live exit's request is natively derivable
  and natively valid one way only, at the original flat interface;
- **`flat_swap_not`** / `flat_swap_valid_not` / `flat_swap_trace_not`: swapping
  the two equal-payload exits in the join row is not native ordered replay,
  not natively valid, and is refuted at the one fixed `JT`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatReachExample

open FlatLetCase
open LetIter.Semantics.Categorical (ofTypeModel)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open MultiExitExample (exits exitTypes twoExit_strict twoExit_swap_not)
open FlatExample (written)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R
local notation "typed" l:max sw:max => FiniteCFG.HasType.erase (Witness.flatTyped (witness l sw))

theorem checked (l : Lv) (sw : Bool) : entryCheck (graph l sw) = true := checked_proof l sw

/-- The global rank check rejects the table: rows `3` and `4` form a cycle. -/
theorem global_rejects (l : Lv) (sw : Bool) : Positional.Rank.check (localTargets (graph l sw)) = false :=
  global_rejects_proof l sw

theorem term (l : Lv) (sw : Bool) : (compileReachable (witness l sw) (checked l sw)).toLetCase.1 = flatTerm l sw :=
  term_proof l sw

/-- The original flat CFG is natively the decoded compiled code. -/
theorem agree (l : Lv) (sw : Bool) :
    PureReplayEqv TEff.pure Δa.toList (graph l sw).erase
      (unpackLink exits ((compileReachable (witness l sw) (checked l sw)).guardedSSA 0)) exits :=
  FlatLetCase.compileReachable_unpack (witness l sw) (checked l sw)

theorem exitLe_iff_written (l l' : Lv) (sw sw' : Bool) :
    ExitLe Δa exits (graph l sw).erase (graph l' sw').erase ↔
      ExitLe Δa exits (written l sw).toSSA (written l' sw').toSSA :=
  exitLe_iff_written_proof l l' sw sw'

theorem valid_iff (l l' : Lv) (sw sw' : Bool) :
    ExitLe Δa exits (graph l sw).erase (graph l' sw').erase ↔ Valid (typed l sw) (typed l' sw') :=
  FlatLetCase.exitLe_iff_valid (witness l sw) (checked l sw)
    (witness l' sw') (checked l' sw')

/-- **Strict request refinement in the live exit of the flat join**, natively
derivable and valid one way only, at the original flat interface. -/
theorem flat_strict :
    (ExitLe Δa exits (graph .lo false).erase (graph .hi false).erase ∧
        ¬ ExitLe Δa exits (graph .hi false).erase (graph .lo false).erase) ∧
      (Valid (typed .lo false) (typed .hi false) ∧ ¬ Valid (typed .hi false) (typed .lo false)) :=
  have up := (exitLe_iff_written .lo .hi false false).mpr twoExit_strict.1.1
  have down := (exitLe_iff_written .hi .lo false false).not.mpr twoExit_strict.1.2
  ⟨⟨up, down⟩, ⟨(valid_iff _ _ _ _).mp up, fun hv => down ((valid_iff _ _ _ _).mpr hv)⟩⟩

/-- **Swapping the two equal-payload exits of the join row is not native
ordered replay**, for any labels. -/
theorem flat_swap_not (l l' : Lv) : ¬ ExitLe Δa exits (graph l false).erase (graph l' true).erase :=
  (exitLe_iff_written l l' false true).not.mpr (twoExit_swap_not l l')

theorem flat_swap_valid_not (l l' : Lv) : ¬ Valid (typed l false) (typed l' true) :=
  fun hv => flat_swap_not l l' ((valid_iff _ _ _ _).mpr hv)

/-- The one fixed `JT`, `MT`, `traceHomPreorder` refutes the swap. -/
theorem flat_swap_trace_not (l l' : Lv) :
    ¬ FixedInterpretationValidity TEff.pure R
      (CategoryTheory.Kleisli.Adjunction.toKleisli (CategoryTheory.ofTypeMonad (CObs Unit Sig)))
      (ofTypeModel (CVal Unit Sig)) (fun X Y => traceHomPreorder X Y) (typed l false) (typed l' true) :=
  fun hv => flat_swap_not l l' ((FlatLetCase.exitLe_iff_traceValid (witness l false) (checked l false)
    (witness l' true) (checked l' true)).mpr hv)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatReachExample
