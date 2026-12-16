# Adding requests to Sail memory

Use [Defs](Defs.lean) to define an API and [Thms](Thms.lean) to reason about
programs. The namespace is `Silmaril.Machine.MemInterface.V2.Sail.Extension`.

**Restriction** answers what an extended machine does when control can only
issue memory requests. **Trace projection** asks whether a machine with a
different state or vocabulary can reproduce the observations of a run that
actually used the API. The first construction is unconditional. The second
needs a simulation.

## Build an extension

1. Choose a memory [interface](../../Defs.lean) `I` and a second interface
   `A` with a command type and a reply type for each command. In `sum I A`
   the commands are `.inl c` and `.inr a`. Each retains its reply type.
   `inl I A` and `inr I A` are ordinary interface arrows.
2. Package the existing [Sail scheduler](../Control/Defs.lean) inputs as
   `M : Model I T E` with fields `State`, `handle` and `env`. The thread
   and memory event types are `T` and `E`. For x86 these inputs include
   `Control.sc` with `Control.noEnv`, `Control.tso` with `XFlush`, or
   [`RA.handler`](../RA/Defs.lean) with `RA.noEnv`.
3. Choose the memory behavior on the joint state. `frame M D` uses
   `M.State × D` and keeps `D` fixed on every memory and environment step.
   A model that gates memory requests can instead supply its own relation.
4. Build `X : Extended I A T E F` from this `base` and an `extra` handler
   on the same state. Run a mixed program with
   `P.run X.handle X.base.env`. Left requests emit left events and right
   requests emit right events. The extra handler can update both components.

The scheduler answers one enabled request in a single effect tick. The model
can disable a request by allowing no reply or represent a long call by several
requests. A handler cannot disable private control ticks. A blocked thread
therefore also needs suitable residual control or a scheduler guard.
Environment steps may occur independently. Initial states, completion,
drainage and fairness are separate choices.

## Forgetting the API

| Domain | Functor and target | Section |
| --- | --- | --- |
| Relational `Extended I A T E F` | `forget I A T E F` to `Model I T E` | `disabled` allows no new requests |
| Total `StepModel (sum I A)` | `forgetStep I A` to `StepModel I` | `defaultStep` takes a reply for each API command |
| `MonadImpl (sum I A)` | `forgetImpl I A` to `MonadImpl I` | No section needed for restriction |

The last two reuse the [original V2 functors](../../Restrict/Defs.lean).
For the relational scheduler the category bundles its two input relations.
An arrow maps states forward and preserves the thread, command, reply and
event of each enabled step. It also preserves every environment step.
An extended arrow has one more obligation for the API handler.
`forget` selects `X.base` on objects and the underlying arrow on morphisms.
It preserves identity and composition and is faithful. `disabled_forget` and
`defaultStep_forgetStep` are equalities of functors. These sections only
witness recovery of the original models.

Restriction keeps the **whole joint state**. To compare with a separately
chosen core, give an arrow `π : X.base ⟶ M`. The `Model.Hom` lemmas transport
finite, infinite and visible runs. `frameProj` drops the passive component
and `frameLift` inserts a fixed value. The composite `frameLift ≫ frameProj`
from core to frame to core is the identity. For a guarded handler the lift
must establish that the chosen states enable the original steps.

## What is preserved

* For a memory program `P`, use `P.map (inl I A)`. By
  [`Control.Program.run_map`](../Control/Thms.lean) and `restrict_inl`,
  `memory_run` gives equality with the base transition system after tagging
  its events. `memory_finite` and `memory_infinite` retain thread and
  environment ticks. `memory_image` describes **all** finite visible words.
  `memory_visible` and `frame_visible` give both directions at fixed
  endpoints. [WHILE translation](../While/Thms.lean) uses the same arrow.
* For deterministic request trees use `run_translate`. To compare different
  deterministic states use [`Supported.run_translate`](../../../Supported/Thms.lean)
  with a commuting step map. Later commands may depend on earlier replies.
* For a mixed run, `expand emit` keeps memory events and replaces an API
  event `f` by `emit f`. `project_iff` characterizes projection of **all
  finite runs** with fixed endpoint map and event interpretation. Each
  source tick must admit a finite target run with the corresponding visible
  word between the mapped endpoints.
* For erasure, `erase_visible` suffices when `π` preserves memory and
  environment steps and every API step projects to zero or more core
  environment steps. `hide P` guesses API replies as private control steps.
  This gives a forward inclusion and can lose blocking information.
  Acquire/release effects may require a visible expansion or a richer target.

## Boundaries and checks

Tagging assigns no atomicity, visibility or happens-before edge. Keep the
backend's access classes and the API's synchronization effects explicit.
A futex wake alone supplies no acquire rule. [RaceUB](../RaceUB.md) checks
plain accesses and can admit every observation after a reachable first fault.
The equivalences for scheduled runs apply to defined executions. Transporting
a whole-program UB result also needs a proof about fault reachability.
Deleting synchronization before a race check can change even a write/write
verdict.

[Checked examples](Tests.lean) reuse the existing synchronization signature,
compare embedded SC with both fault-free race policies, refute unconditional
SC erasure, hide a TSO flush, expand an RA fence and check a write/write
handoff. From the repository root run

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.Extension.Tests
```

These results concern the Sail library. They establish no Linux syscall
refinement, pthread implementation correctness or glibc translation
validation. For the related SSA development see Neel Krishnaswami,
[*ssa-v2*](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The extension and its
proofs here are original.
