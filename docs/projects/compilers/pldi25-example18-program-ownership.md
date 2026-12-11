# Example 18 installed-program ownership

The Tree Borrows instance of `state_interp` owns `has_prog P_t`,
`has_prog P_s`, and `bor_interp sc_rel σ_t σ_s`. Its program assertions
refer to the actual tables used by the reduction relation. `sbor_init`
allocates ghost names for both tables alongside six empty borrow-related
maps. It also exposes the installed functions and `progs_are`, which identifies
tables in any later interpretation by agreement at the same names.
`prog_rel` is a separate persistent assumption indexed by *source* lookup.
For each installed source function it supplies a target lookup and a
`func_rel` proof for applications to related arguments at every index.

## Lean program resource

`Simulation.Program.HasTable` owns `Agree (DiscreteO Table)`, the discrete
finite-table instance of the frozen agreement algebra. `HasFunction` packages
a lookup and the same table resource under an existential. `table_agree`
uses Iris validity to identify two tables at one ghost name. `lookup` then
recovers the exact entry of the operational table, even when the token
hides its table. `dispatch` uses that equality to build a physical
`Entry.Scheduled.Step` under the supplied evaluation frames, selected at
the supplied pool index.

`RelatedTables` has the source-lookup quantifier of `prog_rel`. Its Iris
body assertion is a parameter, so a client can supply its local function
contract and can relate different bodies. `dispatch_related` returns that
assertion along with the two actual pool successors and the same program
ownership. Related arguments, guarded body execution, and resumption are
responsibilities of the body contract and the existing guarded client.
The dispatch rule establishes steps for the specified redexes.

`Cleanup.EmptyMain.restored_cleanup_with_tables` initializes the installed
`main` and `f` tables of #7297. The two `f` bodies store 0 and 10.
Each table's interpretation is proved equal to the corresponding runtime
program at every function name. The entry and writer tokens yield the
lookups used by the checked physical prefix to each protected-write
checkpoint. The same pair of resources frames the Iris update through
publication, physical `EndCall`, and deallocation. This consumer uses the
certified lookup tokens for its fixed tables. A whole-table guarded
`func_rel` proof for those tables is a separate obligation.

## Interpretation inventory

| Frozen field | Checked Lean slice and remaining obligation |
| --- | --- |
| `has_prog P_t`, `has_prog P_s` | `Program.TablesAt` uses the actual finite tables. Agreement and per-function tokens are available. The guarded world family does not yet incorporate a universal `progs_are` interface. |
| `bor_auth` | `Simulation.World` pairs `CallResource.Authority` and the mixed tag and target/source heaplet authorities at the same tables used by its physical relation. General frozen tag-kind transitions and their full-world packaging remain open. |
| `state_rel sc_rel` | `Simulation.World` uses the directional sparse `StateRel` with projected call and heaplet tables. Its scalar relation is a Lean proposition. The general Iris-valued public scalar relation and its resource transport are absent. |
| `call_set_interp` | `CallResource.Interprets` derives live calls, valid tags, uniqueness, and the physical strong ensuring-access condition. The frozen weak no-children and deallocable cases are absent. |
| `tag_interp` | `TagView.Mixed.Interpretation` checks valid tags, both projections, domain agreement, one block per tag, and represented byte control for the admitted kinds. Full control laws for every frozen physical transition remain open. |
| Source and target `state_wf` | Sparse well-formedness appears in the individual physical lemmas. A single successor-closed world owning both judgments across all admitted steps remains open. |
| `pub_cid_interp` | Implemented for the checked call-resource slice. The [public-call registry](pldi25-example18-public-call-ownership.md) tracks persistent tokens and the live-empty or dead-issued alternatives. |
| `tag_tainted_interp` | Implemented for the [source taint slice](pldi25-example18-taint-ownership.md). The registry tracks persistent tokens and physical disabled evidence through literal stores and singleton free. |

The combined `sbor_init` and full `state_interp` remain open. Arbitrary closed
contexts, unrestricted guarded external continuations, divergence,
concurrent adequacy, and whole-program adequacy are outside this result.

## Frozen anchors

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `base_logic/gen_sim_prog.v:11–111` gives the agreement algebra, function
  token, lookup agreement, and fresh-name initialization.
- `tree_borrows/logical_state.v:1467–1546` gives the instance and its initializer.
  Lines 141–172, 320–357, 579–623, 745–754, and 799–828 give the world fields.
- `simulation/gen_log_rel.v:28–38` gives `func_rel` and `prog_rel`.
  `simulation/closed_sim.v:629–693` uses program correspondence, physical
  call dispatch, and body binding. `tree_borrows/adequacy.v:30–48` uses the
  initialized interpretation for the closed program.
