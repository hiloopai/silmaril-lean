# Composite Iris interpretation for the admitted Tree Borrows slice

`Simulation.Composite.Interp` owns a pair of persistent installed program
tables, the directional `Simulation.World`, the public-call registry, and
one source taint registry. The two finite program tables are indices of the
assertion. The runtime used by the checked client is
`Entry.Scheduled.Step (Simulation.Program.denote table)` for each table.
Corresponding function bodies may differ.

The public registry's full-empty fragments use `names.borrow.calls`, the
same ghost name as the borrow world's single call authority. Its public
tokens have a separate authority. Taint uses a separate authority again,
with disabled evidence in the physical source state. The pure directional
relation uses the very call and heaplet tables held by the authoritative
world.

## Empty entry and activated close

`Simulation.init_empty` allocates the call, tag, and two heap-view
authorities. The physical relation and the call and tag interpretations
hold on `Sparse.empty` with each table empty. `Composite.init` combines
this world with the initialized program tables and empty registries
without input ownership.

`Composite.end_call` applies to the published cleanup world with empty
represented heaplets and a singleton call table containing the full empty
payload. The call must already be issued on both sides and its public
token must be present. The actual source tree snapshots must satisfy
`ActivatedExit` and have a covering plan. Every byte has an empty
snapshot or one activated write with the existing parent/cousin
conditions. The live-call sets agree through the directional world.

The cleanup matcher proves target progress and handles every actual
target successor. It computes the matching source close before opening
the frame that returns the registry's full empty fragment. At those
endpoints `Public.take_closed` exchanges the live fragment for issued,
dead evidence, and `Taint.transport_at` proves transport of the same taint
map to the actual source successor. The cleanup update deletes the ghost
call entry using the reclaimed fragment. The continuation receives the
composite with the same names, persistent program tables, registries,
and arbitrary frame.

`Cleanup.EmptyMain.composite_close` starts the same names at the actual
empty singleton pools. The two installed writer bodies store `0` and
`10`. The physical source alignment precedes publication and the
registered public close. There are 15 target selections and 17 source
selections through the paired close, each at slot zero. The fixed client
registers no taint during its prologue. Its empty map can be reindexed
without any physical evidence, while the generic close transports an
arbitrary admitted taint map. The client establishes this concrete
scheduled prefix through close and the recovered composite.

## Frozen anchors and open obligations

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/logical_state.v:805–828,1480–1486,1507–1546` gives the
  products of the borrow world and program ownership, their empty
  initialization, and the separate external result relation.
- `tree_borrows/logical_state.v:607–635,740–754` specifies the live-empty
  or dead-issued public call and the source-only taint field.
- `tree_borrows/step_laws/steps_refl_endcall.v:46–61,119–131` updates
  those fields at the physical close. General snapshots still need the
  disabled-evidence fold over nonchildren-only accesses and the
  call-removal theorem with the full structural WF laws
  (`trees_equal_endcall_law_2.v:303–368` and
  `trees_equal_endcall_law.v:1185–1250`).
- `base_logic/gen_sim_prog.v:11–111` distinguishes installed program
  ownership and function tokens from semantic program correspondence.
  `simulation/gen_log_rel.v:28–38` gives `func_rel` and `prog_rel`.

This is an admitted product of existing interpretations. Full
`state_interp` still needs the Iris-valued scalar relation, general
borrow/tag/call and source/target WF transport, and the broader physical
rules, including arbitrary `EndCall`. Guarded whole-table correspondence
and adequacy remain open.
