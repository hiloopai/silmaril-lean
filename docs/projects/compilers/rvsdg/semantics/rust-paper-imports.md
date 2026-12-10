# Rust model traces as typed RVSDG imports

This increment executes finite action traces for three sequential Rust semantic
fragments—Stacked Borrows, Tree Borrows, and RustBelt `Cell`—through typed
imports in the same numbered RVSDG evaluator (`ActionScript.runGraph`). It
proves a generic trace-preservation theorem (`Adapter.run_eq_replay`) relating
numbered graph execution to direct sequential replay of each model's step
function.

- [Typed-import action-script definitions](../../../../../Silmaril/SSA/RVSDG/ActionScript/Imports/Defs.lean)
- [Trace-preservation theorem](../../../../../Silmaril/SSA/RVSDG/ActionScript/Imports/Thms.lean)
- [Agreement proof](../../../../../Silmaril/Proofs/SSA/RVSDG/ActionScript/Imports/Agreement.lean)
- [Stacked Borrows adapter](../../../../../Silmaril/Languages/Rust/PaperImports/StackedBorrows/Defs.lean)
- [Tree Borrows adapter](../../../../../Silmaril/Languages/Rust/PaperImports/TreeBorrows/Defs.lean)
- [RustBelt `Cell` adapter](../../../../../Silmaril/Languages/Rust/PaperImports/RustBelt/Defs.lean)
- [Worked examples](../../../../../Silmaril/Languages/Rust/PaperImports/Examples.lean)
- Related guides: [Typed RVSDG import equations](rvsdg-import-institution.md) ·
  [State-threaded action scripts lowered to RVSDG](rvsdg-action-script.md)

## Typed profile and model instantiation seams

The bridge separates the RVSDG port-profile layout from the operational
semantics of any specific Rust model across two explicit seams.

### 1. Port-profile seam (`Institution.Imports.Signature`)

`Silmaril.SSA.RVSDG.ActionScript.Imports.signature (Name : Type) : Signature Name Unit`
instantiates the typed-import institution with value sort alphabet `V := Name`
and a single state sort `S := Unit` (`statePorts Name := [.state ()]`):

```lean
def signature (Name : Type) : Signature Name Unit where
  Name := Name
  profile name := ⟨[.state (), .value name], statePorts Name⟩
```

Because each import name is its own value sort, `Adapter.Val := PortType.Val adapter.Operand (fun _ : Unit => State)`
interprets `.value name` as `adapter.Operand name` and `.state ()` as `State`.
Heterogeneous imports in the same trace therefore require no common operand sum
type on graph wires:

- **Entry ports:** `entryPorts names := .state () :: names.map .value` holds
  the starting `State` at port `0` followed by one typed operand port per call
  in trace order.
- **Vertex wiring (`termFrom` / `lower`):** each call is bound via
  `(signature Name).bind` into a simple vertex whose output signature is
  `statePorts Name`. Vertex `0` reads its state from `Origin.arg .head`; each
  later vertex reads the immediately preceding vertex's state output via
  `Origin.output (Lowering.lastIndex (statePorts Name) past) (Lowering.lastPort .head past)`.
  Every vertex reads its operand directly from its own entry argument port via
  `Port.tail`. `Term.toGraph` collects the bindings into a numbered
  `RVSDG.Graph (signature Name).Opcode (entryPorts names) [] (vertexSigs names) (statePorts Name)`.

### 2. Model instantiation seam (`Adapter`)

A model plugs into the generic lowering and evaluator by providing an
`Adapter Action State Observation Fault`:

```lean
structure Adapter (Action State Observation Fault : Type) where
  Name : Type
  Operand : Name → Type
  encode : Action → Sigma Operand
  decode : (name : Name) → Operand name → Action
  decode_encode : ∀ action, decode (encode action).1 (encode action).2 = action
  step : State → Action → Except Fault (State × Observation)
```

- `encode` / `decode` split every candidate `Action` into its import `Name` and
  dependent `Operand` bundle. `decode_encode` must hold for *every* candidate
  action, including actions that `step` will reject, so semantic rejection stays
  inside `step` rather than being dropped during lowering.
- `Adapter.runNamed` unpacks `[state, operand]` at `(signature adapter.Name).profile name`,
  recovers the action via `adapter.decode name operand`, executes `adapter.step`,
  and records the observation or fault in `Effect Observation Fault`.
- `Adapter.runOpcode` transports `Adapter.runNamed op.val` across the opcode's
  profile witness `op.property` via `Eq.ndrec`, matching `ActionScript.Step` for
  `ActionScript.runGraph`.

### Rust model instantiations

| Fragment | `Name` and `Operand` | Tagged `State` and step seam | Distinguishing traces in `Examples.lean` |
| --- | --- | --- | --- |
| Stacked Borrows (`PaperImports.StackedBorrows`) | `retag : Tag` (`Nat`), `write : Tag × Int` | `StackedBorrows.State` (`value : Int`, top-first `stack : List Tag`, `nextTag : Tag`). `StackedBorrows.step` returns `Except Fault (Observation × State)`, aligned to `Adapter.step` via `(step state action).map Prod.swap`. | Child then parent writes succeed (`[1, 0]`, value `9`). Reversing those writes pops tag `2` and faults with `noGrantingItem 2`, skipping the trailing write. |
| Tree Borrows (`PaperImports.TreeBorrows`) | `read : Tag` (`List Nat`), `write : Tag × UInt8`, `retag : Tag × BorrowKind` | `TreeBorrows.State` (encapsulated: `State.mk` and `State.permissions` are `private`; public API exposes `State.initial`, `State.value`, `State.permission`, `State.step`). Uses `State.step` directly; `retag` performs the implicit read without emitting a byte-read observation. | A foreign read leaves a mutable reservation (`[1]`) that activates to `.unique` on write. A write through mutable sibling `[1]` disables `[2]`, so writing via `[2]` faults with `permissionDenied [2] .disabled` before the trailing read. |
| RustBelt `Cell` (`PaperImports.RustBelt`) | `read`, `get : Handle` (`Nat`); `set`, `write : Handle × Word` (`Nat × BitVec 32`) | `RustBelt.State` (`handles : List Location`, `slots : List Slot` tagged `.ordinary Word` or `.cell Word`). Uses `RustBelt.step` directly; `.write` is lowered as a candidate import whose rejection (`writeThroughShared`, or `unknownHandle`/`missingSlot` if lookup fails first) is delegated to `step`. | A `Cell` `set` through handle `0` is visible via aliased handle `2` while ordinary slot handle `1` stays `19`. A direct shared `write` through handle `1` faults with `writeThroughShared 1` after the earlier `read`/`set` and before the trailing `get`. |

## Generic trace preservation theorem

`Silmaril.SSA.RVSDG.ActionScript.Imports.Thms` exports one generic agreement
theorem over arbitrary `Adapter` instances:

```lean
theorem Adapter.run_eq_replay (adapter : Adapter Action State Observation Fault)
    (state : State) (actions : List Action) :
    adapter.run state actions = replay adapter.step state actions
```

### Tagged state, observation/fault encoding, and short-circuiting

- **Tagged state preservation:** the model's `State`—including borrow stacks
  and tag counters (`StackedBorrows.State`), encapsulated permission trees
  (`TreeBorrows.State`), or handle tables and `.ordinary`/`.cell` slot tags
  (`RustBelt.State`)—flows verbatim along the `.state ()` wire. The RVSDG
  evaluator never inspects or strips model tags; each vertex receives the exact
  `State` returned by its predecessor.
- **Observation and fault monad:** `Effect Observation Fault` is
  `ExceptT Fault (StateM (List Observation))`. Placing `ExceptT` *outside*
  `StateM` keeps the accumulated observation log outside the exception abort:
  - On `.ok (next, observation)`, `record` prepends `observation` to the log
    (`modify (observation :: ·)`) and returns `next`.
  - On `.error fault`, `record` throws `fault`. Because `Graph.evalWith`
    sequences vertices through `Monad.bind`, evaluation stops at the first
    faulting vertex without executing any remaining vertices, while keeping
    every observation already recorded in `StateM`.
- **Boundary result (`observe` / `replay`):** `observe` runs the `StateM`
  carrier from `[]` and reverses the log, returning
  `(observations, outcome) : List Observation × Except Fault State` in action
  order:
  - On success, `observations` has one entry per action and `outcome` is
    `.ok finalState` (read from `output.get .head`).
  - On fault, `observations` contains the complete successful prefix before the
    first fault and `outcome` is `.error fault` (the model's original
    diagnostic, with no successor state).
  - Note the contrast with model-local `run` helpers: `StackedBorrows.run`
    already returns `List Observation × Except Fault State`, whereas
    `TreeBorrows.State.run` and `RustBelt.run` return
    `Except Fault (State × List Observation)` and discard prefix observations
    on error. `Adapter.run` and `replay` uniformly retain the successful prefix
    for all three models.
- **Proof and axioms:** `Silmaril.Proofs.SSA.RVSDG.ActionScript.Imports.Agreement`
  proves `eval_from` by induction on `actions` (combining `eval_bind`,
  `read_call`, `read_next`, and `adapter.decode_encode`), relates `replayEffect`
  to `replay` in `run_replayEffect`, and instantiates `eval_from` at `past := []`
  for `run_eq_replay`. Both the proof and public theorem depend only on Lean's
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## API boundaries for downstream AST adapters

Downstream frontends and AST-to-action-plan adapters (such as C4) consume this
layer at the `List Action` boundary without modifying `ActionScript.Imports` or
the three `PaperImports` adapters:

1. **Imports:**
   - `Silmaril.Languages.Rust.PaperImports.{StackedBorrows,TreeBorrows,RustBelt}.Defs`
     for each model's `Name` (with `DecidableEq` and `Repr`), `Operand`, and
     `adapter`.
   - `Silmaril.SSA.RVSDG.ActionScript.Imports.Defs` for `lower`, `signature`,
     `entryPorts`, `statePorts`, `vertexSigs`, `Adapter.names`, `Adapter.input`,
     `Adapter.run`, and `replay`.
   - `Silmaril.SSA.RVSDG.ActionScript.Imports.Thms` for `Adapter.run_eq_replay`.
2. **Caller responsibilities:**
   - Parse source/AST syntax, resolve tags/handles/locations, build the starting
     `State`, and emit a candidate `actions : List Action` (together with any
     frontend admission predicate such as `StackedBorrows.AdmittedTrace` if
     needed; `Adapter.run_eq_replay` holds for *all* `actions` regardless of
     admission).
3. **Graph construction, execution, and proof transfer:**
   - Graph: `ActionScript.Imports.lower (adapter.names actions)`
   - Entry tuple: `adapter.input state actions`
   - Execution: `adapter.run state actions`
   - Proof handoff: `adapter.run_eq_replay state actions` immediately reduces
     numbered RVSDG execution to `replay adapter.step state actions`, so
     downstream soundness proofs only need to relate AST/source execution to
     `replay adapter.step` rather than re-proving graph wiring, profile
     transport, or table evaluation.
4. **Encapsulation and evaluation boundary:**
   - `StackedBorrows` and `RustBelt` expose their definitions via
     `@[expose] public section`, so concrete traces reduce by kernel `rfl`.
   - `TreeBorrows` keeps `State.mk` and `State.permissions` `private` and does
     not mark `State.step`/`State.initial`/`State.permission` `@[expose]`;
     downstream code must construct states with `State.initial`, observe them
     through `State.value` and `State.permission`, and check concrete runs via
     executable evaluation (`#guard` with `meta import`) rather than kernel `rfl`.
5. **Non-goals at this boundary:**
   - Multi-region control flow (`γ`, `θ`, `φ`), value-producing vertices whose
     outputs feed later operands (operands here are static entry arguments),
     syntactic admission checking, and equivalence with full papers, Miri, or
     `rustc`.

## Scope and sources

The theorem relates numbered RVSDG execution to the repository's finite
operational fragments. Its inputs are candidate action lists with supplied
operands. Source or MIR lowering, validation of those action lists, loops,
concurrency, C, and correspondence with the full papers, Miri or Rust source
semantics are outside its scope.

- Ralf Jung, Hoang-Hai Dang, Jeehoon Kang and Derek Dreyer, *Stacked Borrows:
  An Aliasing Model for Rust*, POPL 2020, §3.2 and §§6.1–6.3, Figs. 2–4.
  The authors' PDF has SHA-256
  `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439`.
  [DOI](https://doi.org/10.1145/3371109) · [PDF](https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf)
- Neven Villani, Johannes Hostert, Derek Dreyer and Ralf Jung, *Tree Borrows*,
  PLDI 2025, Fig. 1 and §§2.1–2.3, 3.2. The distinguishing traces follow
  §2.2 Examples 7 and 8. [DOI](https://doi.org/10.1145/3735592)
- Ralf Jung, Jacques-Henri Jourdan, Robbert Krebbers and Derek Dreyer,
  *RustBelt: Securing the Foundations of the Rust Programming Language*,
  POPL 2018, §§2.5.1, 4.3, 5.3 and 6.1. The authors' PDF has SHA-256
  `cadcc31e287cdb19b9faeffd807d85496c235b45259a16f9c1ac3a8acfad5cd9`.
  [DOI](https://doi.org/10.1145/3158154) · [PDF](https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf)

## Checks

`Silmaril/Languages/Rust/PaperImports/Examples.lean` exercises six traces—one
success and one fault per model. Stacked Borrows (with `AdmittedTrace` checks)
and RustBelt use kernel reduction (`rfl`); Tree Borrows uses executable
`#guard` checks through its public API.

```sh
lake build --wfail +Silmaril.SSA.RVSDG.ActionScript.Imports.Thms +Silmaril.Languages.Rust.PaperImports.Examples
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Languages/Rust/PaperImports/Examples.lean
scripts/check-layout.sh
lake build --wfail +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.Check.Defs
make check CHECK_TARGETS="$(make -s scope BASE=HEAD^)"
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Silmaril.Proofs.SSA.RVSDG.ActionScript.Imports.Agreement
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Silmaril.SSA.RVSDG.ActionScript.Imports.Thms
```
