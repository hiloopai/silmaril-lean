# Validate an SSA rewrite with a native LetIter equation

**A native proof can certify an ordered MLIR rewrite or a rewrite
under a total heap contract.** The certificate has a different type
in each case. The examples below start with native equations and end
with the guarantees needed by the client.

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
wrote *ssa-v2*, including λ_iter, λ_lab, their models and the threaded
heap calculus. The source pin is
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For the original λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).
This supplement to the [release checklist](release.md#release-checklist)
uses public main at [2c7bfbb](https://github.com/hiloopai/silmaril-lean/commit/2c7bfbb417cce71a874868981838356f0b540d16),
16 December 2026, plus the [new MLIR validation theorems](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/LetIter/Thms.lean).
The [current import test](current.md#check-the-public-imports) includes
both examples. See [earlier checks](checks.md) for dated replay counts.

## Which comparisons are complete?

| Evidence | Accepted claim | Boundary |
| --- | --- | --- |
| [Positional LetIter · #12662](../../../Silmaril/Calculi/SSABridge/Reflection/README.md) | At the matching signature, `toIter_eqv_iff` and `toIter_pEqv_iff` preserve and reflect intrinsic equations, even with open inputs and nested loops. Both native quotients have an inverse on classes. The indexed term model separates the computation classes. | Use `AbortEquiv`. For historical `Equiv`, `sequenceAborts_eqv_iff` sequences aborts on both sides. The [raw separation](../guides/ssa-native-equations.md) stands. These results do not identify arbitrary graph or parallel theories. |
| [Recursive SCF · #12661](../guides/mlir-ssa-recursive-captures.md) | Quotation and decoding are inverses at the generated signature. Closing captures preserves and reflects the full ordered observations at every nesting depth. `Indexed.satisfaction` identifies their equality with the institutional test in the selected model. | Typed scalar structured control, atomic primitive requests, hidden internal step counts. Equality in one concrete model does not supply a universal equation. |
| [Standard threaded S8 · #12652](../guides/ssa-heap-total.md) | One total typing of a real region or label suffices for full λ_lab equality to lift at either flag. The replacement keeps the total typing and grade or entry promises. | The contracts, effects and equation table are those of the standard heap. [Other valid contracts](../guides/ssa-total-exits.md) can defeat lifting even with two total typings. |
| [Partial standard S8 · #12659](../guides/ssa-heap-exchanges.md) | The [inner separation](../guides/ssa-heap-cycles.md) survives all eleven exchanges. For the two scheduler layouts on inhabited inputs, any sufficient selection must allow at least one of `forkJoin`, `forkFirst`, `newlockDestroy`, `acquireRelease`. | Each cancellation breaks the test. This gives no sufficiency result. With only two partial typings the full outer flag is still open. |
| [Sail lifetimes · #12663](../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md) | For certified finite words, exclusive byte ownership rules out both race policies. SC, synchronized RA and drained FIFO TSO agree on replies and final allocator heap. The pinned scheduler can replay the word. A 13-turn client allocates and frees across fork and join. | One initialized numeric byte per ticket. No address reuse within the word. TSO drains at lifetime boundaries. Raw reuse can succeed with a fresh generation. Failure, arbitrary schedules and infinite reuse are outside this comparison. |

## Validate a nested capture

Keep the result of a nested loop in a redundant binding, then
return it. The native equation certifies exactly the same ordered
observations at every input and store. A second candidate captures
the wrong bound. It has the same finite answer on the example
input but makes different calls there. One concrete trace mismatch
rules out a native equation.

`validate_native` accepts **independently typed** positional LetIter
syntax, even if its intermediate types differ from the lowering.
The comparison interprets that candidate in the free action model
of the ordered primitives. `native_observes_iff` compares the
result to runs of the closed SCF machine. It covers return, a
tagged fault with its store, a disabled request, a silent infinite
tail and a coherent infinite event stream. It makes no claim about
a separate native runtime.

```lean
module
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.LetIter.Thms
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Thms

open Silmaril.Calculi.SSABridge (Op context toIter toIter_typed typeCode)
open Silmaril.Calculi.SSABridge.Reflection (Typed eval)
open Silmaril.Isotope.LetIter.LocallyNameless (AbortEquiv Tm)
open Silmaril.MLIRSSA.Ordered (frame outcome)
open Silmaril.MLIRSSA.Ordered.Loops
open Captures Captures.Recursive

namespace CaptureClient

abbrev S := sig (Instr Walk.Op)
abbrev inputs : SSA.Ctx S := [frame [row Chunks.Inputs]]
abbrev result : S.Ty := outcome (row Chunks.Byte)
abbrev source : SSA.Tm S .imp inputs result := Captures.Recursive.lower Chunks.program
abbrev candidate : Tm Empty (Op S) inputs.length := .let₁ (toIter source) (.bv 0)

theorem typed : Typed inputs candidate result :=
  .let₁ (toIter_typed source) .bv

theorem accepted :
    AbortEquiv false .nil (context inputs) candidate (toIter source) (typeCode result) :=
  .equiv (.letEta (toIter_typed source))

theorem runs (M : Model (Instr Walk.Op)) (x : Silmaril.MLIR.Arith.Env Chunks.Inputs)
    (s : M.State) (o : Traces.Observation M (row Chunks.Byte)) :
    Traces.observes (Traces.start M (Captures.Recursive.close Chunks.program) (input M x) s) o ↔
      Traces.treeObserves (eval (Traces.free M).interp typed (.unit, (input M x, s))) o :=
  native_observes_iff M Chunks.program typed accepted x s o

theorem rejected :
    ¬ AbortEquiv false .nil (context inputs) (toIter source)
        (toIter (Captures.Recursive.lower Chunks.wrong)) (typeCode result) :=
  fun h => Chunks.rejected (Indexed.holds_of_native Chunks.model Chunks.program Chunks.wrong h)

end CaptureClient
```

## Keep a threaded heap contract

Here the certificate compares the translations of two *real*
regions through Krishnaswami's `D`. The flag inside `AbortEquiv`
is the native purity threshold. The independent Boolean `b`
selects the threaded equation rules. Only the first region needs
a total typing. The proof returns the refined equation and the
replacement typing. For labels use `heap_lab` and `same_lab` with
the additional argument of the decoded label.

```lean
module
import Silmaril.Calculi.SSABridge.Reflection.Thms
import Silmaril.SSA.RestrictiveExits.Terminating.Thms

open SSA SSA.Ref SSA.Std
open scoped SSA.ProdAlg
open Silmaril.Calculi.SSABridge (context toIter typeCode toIter_D_eqv_iff)
open Silmaril.Isotope.LetIter.LocallyNameless (AbortEquiv)
open Silmaril.SSA.RestrictiveExits.Terminating (same_reg heap_reg)

namespace HeapClient

abbrev test {S : Sig} {Γ : Ctx S} {l : S.LTy} (r r' : Reg S Γ l) :=
  AbortEquiv false .nil (context Γ) (toIter r.D) (toIter r'.D) (typeCode l.erase)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (thr N).parts Γ l} {P : CAssn (thr N) Γ} {ε : Fx} {r r' : Reg sig Γ l}

theorem rewrite_total (b : Bool)
    (h : test r r')
    (d : CDer (specs N) (eff N) (ax N) (.reg .tot L (r.emb (thr N)) P ε)) :
    CDer (specs N) (eff N) (ax N) (.eqReg b L (r.emb (thr N)) (r'.emb (thr N)) P) ∧
      CDer (specs N) (eff N) (ax N) (.reg .tot L (r'.emb (thr N)) P ε) := by
  have e : LEqv r r' := toIter_D_eqv_iff.mp h
  exact ⟨heap_reg e d, same_reg e d⟩

end HeapClient
```

## Run both clients

From the repository root with the pinned toolchain, build the public
imports, replay the new theorem module, then run the examples
independently. The Sail guide has a separate
[public client](../../../Silmaril/Machine/MemInterface/V2/Sail/LifetimeOwnership/README.md#public-client).

```sh
set -eu
m=Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive
lake build --wfail +$m.LetIter.Thms +$m.Chunks.Thms +Silmaril.SSA.RestrictiveExits.Terminating.Thms
lake env leanchecker --fresh $m.LetIter.Thms
lake env python3 - <<'PY'
import re, subprocess
from pathlib import Path

page = Path("docs/ssa/ssa-v2/acceptance.md")
clients = re.findall(r"^```lean\n(.*?)^```$", page.read_text(), re.M | re.S)
assert len(clients) == 2
for src in clients:
    subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
                   input=src, text=True, check=True)
PY
```
