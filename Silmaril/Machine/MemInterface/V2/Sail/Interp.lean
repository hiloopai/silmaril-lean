module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs
import Silmaril.Machine.MemInterface.V2.MonadImpl.Defs
import Silmaril.Machine.MemInterface.V2.Free.Defs

/-!
# `MemStep` as a `MonadInterface`; `FreeI.interp` corollary

A `MemStep cfg σ` (the pure-state oracle seam from `V2.Sail.Defs`) is
definitionally a `(c : (V2.interface cfg).Cmd) → StateM σ ((V2.interface cfg).Reply c)`:

```
MemStep cfg σ
  = (c : V2.Cmd cfg)   → σ → V2.Reply cfg c × σ
  ≅ (c : I.Cmd)        → StateM σ (I.Reply c)      where I = V2.interface cfg
  = MonadInterface I (StateM σ)
```

`MemStep.instMonadInterface` packages this as a `MonadInterface` instance so
that `FreeI` programs can be run against the oracle via `FreeI.interp`.

## Single-command corollary

`MemStep.interp_perform` states that for the simplest `FreeI` program
`FreeI.request c .ret` (issue one command, return the reply), `FreeI.interp`
reduces to a single oracle call:

```
FreeI.interp (.request c .ret) = step c   :  StateM σ (I.Reply c)
```

Combined with `instrMem_iff` from `V2.Sail.Thms`, this closes the triangle:

```
instrMem  ←────────────────────→  MemOp.run = some
                                       ↑
                           step c = FreeI.interp (.request c .ret)
```
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open MemInterface
open Silmaril.Machine.MemInterface.V2.MonadImpl (MonadInterface)
open Silmaril.Machine.MemInterface.V2.Free (FreeI)

/-! ## `MonadInterface` instance -/

/-- A `MemStep` oracle gives a `MonadInterface (V2.interface cfg) (StateM σ)` instance:
    `perform c := step c` treats each command as a `StateM` action that runs the
    oracle and returns the reply, threading the state through.

    This is the bridge between the **pure-state oracle** design of `V2.Sail.Defs`
    and the **monadic handler** API of `V2.MonadImpl.Defs`. -/
def MemStep.instMonadInterface {cfg : V2.Config} {σ : Type}
    (step : MemStep cfg σ) : MonadInterface (V2.interface cfg) (StateM σ) :=
  ⟨fun c => step c⟩

/-! ## Single-command interpretation corollary -/

/-- A `FreeI` program that issues exactly one command and returns the reply
    reduces, under `FreeI.interp`, to a single oracle call.

    With `haveI := step.instMonadInterface`, the `FreeI` tree
    `FreeI.request c .ret` runs `perform c = step c` and returns. -/
theorem MemStep.interp_perform {cfg : V2.Config} {σ : Type}
    (step : MemStep cfg σ) (c : V2.Cmd cfg) :
    letI : MonadInterface (V2.interface cfg) (StateM σ) := step.instMonadInterface
    (FreeI.interp (.request c .ret) : StateM σ _) = step c := by
  -- Unfold FreeI.interp on a request: = perform c >>= fun r => interp (.ret r)
  --                                   = perform c >>= fun r => pure r
  --                                   = perform c >>= pure
  --                                   = step c            (by bind_pure + def of perform)
  simp only [FreeI.interp_request, FreeI.interp_ret, MemStep.instMonadInterface,
             MonadInterface.perform]
  -- Goal: (step c >>= pure) = step c
  -- StateM σ α = σ → α × σ; bind_pure holds by funext + definitional reduction.
  funext s
  simp only [bind, StateT.bind, pure, StateT.pure, Prod.mk.eta]

end Silmaril.Machine.MemInterface.V2.Sail
