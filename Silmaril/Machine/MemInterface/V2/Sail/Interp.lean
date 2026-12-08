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
  = perform field of MonadInterface I (StateM σ)
```

`MemStep.toMonadInterface` packages this as a `MonadInterface` instance so that
`FreeI` programs can be run against the oracle via `FreeI.interp`.

## Single-command corollary

`MemStep.interp_perform` states that for the simplest `FreeI` program
`.request c .ret` (issue one command, return the reply), `FreeI.interp`
reduces to a single oracle call.  This closes the triangle:

```
  instrMem (Thms)                         MemOp.run (Thms)
      ↕  instrMem_iff                          ↕
  instrMem ←────── MemBlock.toLambdaSSA ──→ block.denote = some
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
def MemStep.toMonadInterface {cfg : V2.Config} {σ : Type}
    (step : MemStep cfg σ) : MonadInterface (V2.interface cfg) (StateM σ) :=
  ⟨fun c => step c⟩

/-! ## Single-command interpretation corollary -/

/-- A `FreeI` program that issues exactly one command and returns the reply
reduces, under `FreeI.interp` with `step.toMonadInterface`, to a single oracle call.

Combined with `instrMem_iff` from `V2.Sail.Thms`, this bridges the flat
sequential denotation and the free-monad interpreter. -/
theorem MemStep.interp_perform {cfg : V2.Config} {σ : Type}
    (step : MemStep cfg σ) (c : V2.Cmd cfg) :
    letI : MonadInterface (V2.interface cfg) (StateM σ) := step.toMonadInterface
    FreeI.interp (.request c .ret) = step c := by
  letI : MonadInterface (V2.interface cfg) (StateM σ) := step.toMonadInterface
  -- FreeI.interp (.request c .ret)
  --   = perform c >>= fun r => interp (.ret r)      [interp_request]
  --   = perform c >>= fun r => pure r               [interp_ret]
  --   = step c >>= pure                             [toMonadInterface: perform c = step c]
  --   = step c                                      [bind_pure for StateM]
  simp only [FreeI.interp_request, FreeI.interp_ret]
  -- Goal: MonadInterface.perform c >>= pure = step c
  -- `perform c` reduces definitionally to `step c` by `toMonadInterface`
  show step c >>= pure = step c
  funext s
  simp [bind, StateT.bind, pure, StateT.pure]

end Silmaril.Machine.MemInterface.V2.Sail

end
