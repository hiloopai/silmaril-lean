module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatPairExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReach.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.PairReply.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatPairExample

/-! # Regression: destructuring an effectful pair reply in a reachable-ranked flat table

`graph l sw` (`FlatPairExample.Defs`) evaluates the request `r_l(a) : () × ()`
once and binds both reply components with `let₂`. It tests the first
component and jumps to the join row `0` with the second (or the first, when
`sw`), which returns it at the single exit. Rows `1` (itself destructuring a
pair) and `2` form an unreachable cycle.

- **`checked`, `global_rejects`**: the reachable-only check accepts every
  instance, but the global rank check rejects it (the dead cycle). No
  condition is imposed on the dead rows;
- `term`: `compileReachable` emits `flatTerm l sw`, which keeps the single
  `let₂` of the request;
- **`agree`**: the original flat CFG is natively the decoded compiled code;
- `exitLe_iff_pick`: native `ExitLe` between two such tables is LetCase
  refinement of the corresponding `PreTestPairReplyExample.pick` (or
  `swapped`) terms. The flat runs are their runs under the injective exit tag;
- **`flat_label_iff`**: the live request's label step `l ≤ l'` is exactly
  native ordered replay at the original flat interface (strict for
  `lo < hi`), and exactly native ordered validity (`flat_label_valid_iff`);
- **`flat_swap_not`** / `flat_swap_valid_not`: swapping the two used reply
  components is neither natively derivable nor natively valid, for any labels.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatPairExample

open FlatLetCase
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample (Sig Δa pick_iff swapped_not)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.product N N) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R
local notation "typed" l:max sw:max => FiniteCFG.HasType.erase (Witness.flatTyped (witness l sw))

theorem checked (l : Lv) (sw : Bool) : entryCheck (graph l sw) = true := checked_proof l sw

/-- The global rank check rejects the table: rows `1` and `2` form a cycle. -/
theorem global_rejects (l : Lv) (sw : Bool) : Positional.Rank.check (localTargets (graph l sw)) = false :=
  global_rejects_proof l sw

theorem term (l : Lv) (sw : Bool) : (compileReachable (witness l sw) (checked l sw)).toLetCase.1 = flatTerm l sw :=
  term_proof l sw

/-- The original flat CFG is natively the decoded compiled code. -/
theorem agree (l : Lv) (sw : Bool) :
    PureReplayEqv TEff.pure Δa.toList (graph l sw).erase
      (unpackLink exits ((compileReachable (witness l sw) (checked l sw)).guardedSSA 0)) exits :=
  FlatLetCase.compileReachable_unpack (witness l sw) (checked l sw)

theorem valid_iff (l l' : Lv) (sw sw' : Bool) :
    ExitLe Δa exits (graph l sw).erase (graph l' sw').erase ↔ Valid (typed l sw) (typed l' sw') :=
  FlatLetCase.exitLe_iff_valid (witness l sw) (checked l sw) (witness l' sw') (checked l' sw')

/-- **The live request's label law at the original flat interface.** -/
theorem flat_label_iff (l l' : Lv) :
    ExitLe Δa exits (graph l false).erase (graph l' false).erase ↔ l ≤ l' :=
  (exitLe_iff_pick_proof l l' false false).trans (pick_iff l l')

theorem flat_label_valid_iff (l l' : Lv) : Valid (typed l false) (typed l' false) ↔ l ≤ l' :=
  (valid_iff l l' false false).symm.trans (flat_label_iff l l')

/-- **Swapping the used reply components is not native ordered replay.** -/
theorem flat_swap_not (l l' : Lv) : ¬ ExitLe Δa exits (graph l false).erase (graph l' true).erase :=
  (exitLe_iff_pick_proof l l' false true).not.mpr (swapped_not l l')

theorem flat_swap_valid_not (l l' : Lv) : ¬ Valid (typed l false) (typed l' true) :=
  fun hv => flat_swap_not l l' ((valid_iff _ _ _ _).mpr hv)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatPairExample
