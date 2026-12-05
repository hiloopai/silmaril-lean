module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Example

/-! # Regression: a write before a backedge, read by the next request

`loopR` reads its writable register `r` as the request operand. It writes
`r := y` with the reply, then leaves through the second ordered exit or
jumps back.

**Checked:**
- `r` is not read-only (`not_readOnly'`), so #8202's read-only bridge does
  not apply.
- `mut_ne_stale'`: from `r = 7`, after the reply `3`, the mutable run asks
  `query 3`, the value just written, while the stale run asks `query 7`.
- `bridge_and_separation'`:
  - both compilations accept: the versioned one (`compile`) and the stale
    one (`elaborateCaptures`, which treats `r` as a read-only capture);
  - the versioned elaboration is typed. `r : num` is an input, and every row
    parameter is `unit × (num × unit)`, carrying the live value of `r`;
  - from any store, the actual mutable RTL run (with numbered ordered exits)
    is the versioned elaboration's run, and the lexical run (which restarts
    every visit from the initial store) is the stale elaboration's run;
  - so the two compilations have different runs.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.MutableExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (region)

theorem not_readOnly' : ¬ CFG.Cyclic.Captures.ReadOnly (Finset.univ.image names) loopR := not_readOnly

/-- **The written value is the next request operand.** -/
theorem mut_ne_stale' (σ : Reg → Value Atom) (hs : σ (N 0) = atom 7) :
    (CFG.Cyclic.run (treeModel instr) loopR σ >>= fun t => pure (treeExitNumber exits (obs t))) ≠
      (CFG.Cyclic.runSSA (treeModel instr) loopR σ >>= fun p => pure (treeExitNumber exits p)) :=
  mut_ne_stale σ hs

/-- **Both compilations accept, the versioned one is typed, each run is the
matching RTL run, and the two are separated.** -/
theorem bridge_and_separation' :
    ∃ target stale',
      compile loopR exits names = some target ∧
      elaborateCaptures loopR exits names = some stale' ∧
      target.HasType inputTypes (fun _ => rowType) (fun _ => num) ∧
      (∀ (σ : Reg → Value Atom) (env : Env Atom), env 0 = σ (N 0) →
        (CFG.Cyclic.run (treeModel instr) loopR σ >>= fun t => pure (treeExitNumber exits (obs t))) =
          region instr env target.erase ∧
        (CFG.Cyclic.runSSA (treeModel instr) loopR σ >>= fun p => pure (treeExitNumber exits p)) =
          region instr env stale'.erase) ∧
      region instr (fun _ => atom 7) target.erase ≠ region instr (fun _ => atom 7) stale'.erase :=
  bridge_and_separation

end Silmaril.Isotope.Bridge.NamedFlat.MutableExample
