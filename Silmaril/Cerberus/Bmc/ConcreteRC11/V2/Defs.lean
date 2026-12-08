module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs
public import Silmaril.Machine.MemInterface.V2.Fence.Defs

/-!
# Typed classification of V2 memory commands as Cerberus RC11 forms

This file defines the bridge between the **shared generic Sail V2 memory
interface** (`Silmaril.Machine.MemInterface.V2`) and the **Cerberus BMC
concrete RC11 candidate classification** (`Silmaril.Cerberus.Bmc.ConcreteRC11`).

## `SuccessReply`: abort-free completion witness

`SuccessReply cfg cmd` is the success-only projection of `V2.Reply`:

| `Cmd`                   | `SuccessReply`    | `V2.Reply` (reference)               |
|-------------------------|-------------------|--------------------------------------|
| `read n nt _`           | `ReadResult n nt` | `Except cfg.abort (ReadResult n nt)` |
| `write _ _ _ _ _`       | `Unit`            | `Except cfg.abort Unit`              |
| `barrier _`             | `Unit`            | `Unit`                               |

The abort alternative of `Except abort` is not representable in `SuccessReply`,
so it structurally witnesses a non-aborting completion.

## `OrdinaryCompletion`: gated single-event bridge

`OrdinaryCompletion cfg isOrdinary` is parameterized by a caller-supplied
access classifier `isOrdinary : Cmd cfg → Bool`.  It stores:

- `cmd : Cmd cfg` — the completed command
- `successReply : SuccessReply cfg cmd` — non-abort reply witness
- `hOrdinary : isOrdinary cmd = true` — proof that the command passes the classifier
- `order : Order` — externally supplied C memory-order for reads/writes
- `fenceProj : cfg.barrier → Order` — externally supplied fence-kind projection

Because `hOrdinary` must be supplied at construction time, an
`OrdinaryCompletion cfg isOrdinary` for a command `cmd` with
`isOrdinary cmd = false` is **impossible to construct**.  The smart
constructor `OrdinaryCompletion.mk?` checks the predicate and
produces `none` for non-ordinary commands.

`OrdinaryCompletion.form` maps the command to a `ConcreteRC11.Form`:

| `Cmd`                   | `Form`                     |
|-------------------------|----------------------------|
| `read _ _ _`            | `Form.load oc.order`       |
| `write _ _ _ _ _`       | `Form.store oc.order`      |
| `barrier k`             | `Form.fence (oc.fenceProj k)` |

## What this is not

* **No x86-TSO = RC11 claim.**  No x86 instance is referenced here.
* **No arbitrary x86 AccessType-to-C-Order defaults.**  `fenceProj` is an
  explicit, caller-supplied parameter.
* **No silent decoding of atomic-half RMW as ordinary.**  The `isOrdinary`
  parameter is what gates this; callers that need to exclude atomic-half
  accesses (e.g. x86 `atomicReadAcc`, `atomicWriteAcc`) encode that in their
  supplied predicate.
* **No po, rf, co claims.**  Candidate structure — raw program order, reads-from,
  coherence order, matching / range / address / guards — is supplied by the
  `Candidate` unchanged; this bridge classifies the `Form` of a single event.
  It does not derive or imply candidate consistency.
* **No overlap with the SC/TSO model bridge or dialect.**
-/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11.V2

open Machine.MemInterface.V2 (Config Cmd ReadResult)
open Machine.MemInterface.FenceKind (FenceKindCat)

/-! ## Success-only reply type -/

/-- The success-only reply for a completed V2 command.

The abort alternative of `Except abort` is not representable here, so a
`SuccessReply` structurally witnesses a non-aborting completion. -/
def SuccessReply (cfg : Config) : Cmd cfg → Type
  | .read  n nt _      => ReadResult n nt
  | .write _ _ _ _ _   => Unit
  | .barrier _         => Unit

/-! ## Parameterized ordinary completion -/

/-- A successfully completed V2 command that has passed a caller-supplied
ordinary-access classifier.

The structure is parameterized by `isOrdinary : Cmd cfg → Bool`.  The field
`hOrdinary : isOrdinary cmd = true` stores proof that `cmd` passes the
classifier.  It is impossible to construct an `OrdinaryCompletion cfg isOrdinary`
for a command `cmd` with `isOrdinary cmd = false`.

`order` and `fenceProj` are both externally supplied; no C memory-order or
fence kind is derived from the access descriptor. -/
structure OrdinaryCompletion (cfg : Config) (isOrdinary : Cmd cfg → Bool) where
  /-- The completed Sail V2 command. -/
  cmd : Cmd cfg
  /-- Witnesses the successful, non-aborting reply. -/
  successReply : SuccessReply cfg cmd
  /-- Proof that `cmd` passes the caller-supplied ordinary-access classifier. -/
  hOrdinary : isOrdinary cmd = true
  /-- Externally supplied C memory-order annotation for read/write events. -/
  order : Order
  /-- Explicit fence-kind-to-C-order projection for barrier events. -/
  fenceProj : cfg.barrier → Order

/-- Smart constructor: attempt to build an `OrdinaryCompletion` for `cmd`.
Returns `none` if the classifier rejects the command (`isOrdinary cmd ≠ true`),
so non-ordinary commands are silently gated out. -/
def OrdinaryCompletion.mk? {cfg : Config} (isOrdinary : Cmd cfg → Bool)
    (cmd : Cmd cfg) (sr : SuccessReply cfg cmd)
    (order : Order) (fenceProj : cfg.barrier → Order) :
    Option (OrdinaryCompletion cfg isOrdinary) :=
  if h : isOrdinary cmd = true then
    some ⟨cmd, sr, h, order, fenceProj⟩
  else
    none

/-- Map an `OrdinaryCompletion` to its `ConcreteRC11.Form`. -/
def OrdinaryCompletion.form {cfg : Config} {isOrdinary : Cmd cfg → Bool}
    (oc : OrdinaryCompletion cfg isOrdinary) : Form :=
  match oc.cmd with
  | .read _ _ _        => .load oc.order
  | .write _ _ _ _ _   => .store oc.order
  | .barrier k         => .fence (oc.fenceProj k)

/-- Wrap `form` in an `Event` with a supplied thread tag. -/
def OrdinaryCompletion.event {cfg : Config} {isOrdinary : Cmd cfg → Bool}
    (oc : OrdinaryCompletion cfg isOrdinary) (thread : Thread) : Event :=
  ⟨thread, oc.form⟩

/-! ## Fence-kind renaming -/

/-- Compose a `FenceKindCat.Hom` renaming with a target projection. -/
def compFenceProj {K K' : FenceKindCat} (ρ : K ⟶ K')
    (proj' : K' → Order) : K → Order :=
  proj' ∘ ρ.fn

end Silmaril.Cerberus.Bmc.ConcreteRC11.V2
