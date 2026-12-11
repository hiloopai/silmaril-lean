# Cerberus BMC CAT (C1)

This is an executable **AST-level** model over `Fin n`, not a standalone C
checker. [`Env`](../../../Silmaril/Cerberus/Bmc/Cat/Defs.lean) supplies raw event
classifications, oriented primitive relations, guard bits (`active`), and an
extraction mask (`visible`). It imports neither the C execution graph nor an
SMT encoder. A later bridge must justify those inputs, including `rf` oriented
write-to-read and `co` from earlier to later. The abstraction deliberately
permits primitive assignments that no C execution would realize.

## Source pin

[`rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a).
These hashes cover the raw upstream files (not vendored here):

| File | SHA-256 |
|---|---|
| [`backend/bmc/bmc_cat.ml`][cat] | `6d96d7fa6cd1685b12e79ef586ef28e951e79028f589765a813348c04c7a23fa` |
| [`backend/bmc/bmc_conc.ml`][conc] | `4de27f22ca6f9ec148569b3ac389fa3e32ce915a4d4e59f0e99bcb52768e4b07` |
| [`runtime/bmc/rc11.cat`][rc11] | `c303e6c95d9c12c685bc8fa40866c03b2efe2e66547091d58eb3048a83d14a1b` |

The path is [`bmc_incremental.ml`][incremental] `mk_memory_module` (when
`bmc_conf.parse_from_model` is true): `CatParser.load_file` →
`GenericModel.compute_executions` → `MemoryModelCommon.extract_executions` with
`GenericModel.extract_execution`. The other branch uses `RC11MemoryModel` and
is **not** what is ported here.

## Coverage and proof boundary

The theorem names below have prefix `Silmaril.Cerberus.Bmc.Cat`. They compare Lean
Boolean evaluation to Lean propositions, not to OCaml or Z3 executions.

| Pinned upstream source | What C1 covers | Verification / limits |
|---|---|---|
| `CatFile.set`, `GenericModel.baseset_to_filter`, `set_to_filter` | Set union/intersection/difference/complement. `U` is the entire candidate universe, independent of activity; `M = R ∪ W`. | `SetExpr.eval_iff`. Base event classification is not proved. |
| `CatFile.simple_expr`, `GenericModel.id_to_z3_raw`, `id_to_z3`, `simple_expr_to_z3` | Raw primitive/ref lookup, inverse, union/intersection/difference, composition with an active pivot, set identity, Cartesian product, optional. Raw `id`, `[U]` and the identity in `?` do not require active endpoints. `rf_inv` flips `rf`; the two location classifiers use only their diagonal. | `SimpleExpr.eval_iff`, `SimpleExpr.guarded_eval_iff`. Primitive construction, event/aid/Z3 equality correspondence and lookup correspondence are not proved. |
| `CatFile.expr`, `GenericModel.expr_to_z3` | Guard both binding endpoints. `+` computes **least** nonempty closure over the guarded edges; `*` adds identity on active events only. | `Expr.eval_iff`, `Matrix.plus_iff`, `Env.guarded_path_iff`. The latter places *every* vertex of a nonempty path in the active subtype. This does not prove the least-closure choice agrees with all solver models. |
| `CatParser.get_domain_range_id`, `get_domain_range_simple_expr`, `get_domain_range_expr`, `strip_hd_set`, `strip_tl_set`, `simplify_sequenced_exprs`; `GenericModel.mk_assertion`, `mk_assertion_for_binding` | Compute endpoint filters before stripping. Lean sets cells outside the filters to false; the pinned solver emits explicit false equations there (see below). | `Expr.evalBinding_iff` reflects prepared binding semantics entrywise. The source transformations are transcribed, not proved equivalent to OCaml or to the unprepared expression for arbitrary inputs. |
| `CatParser.load_file`; `GenericModel.mk_decls_and_fnapps`, `lookup_id`, `compute_executions` | Evaluate uniquely named lets in dependency order. Exactly one reserved `__bmc_hb` definition is required and its matrix is exposed; it is not an ordinary name. | Missing names, duplicates, absent/reserved hb rejected. No forward references in binding order or explicit recursive lets; upstream predeclares all ordinary names and asserts equations jointly. No base assertions, kill/memop VCs, or model search. |
| `CatParser.constraint_expr`, `GenericModel.mk_constraint`, `MemoryModelCommon.mk_decl` | Ordinary empty, irreflexive and acyclic checks apply to active endpoints. Acyclicity tests nonempty cycles; upstream instead asserts edges increase a fresh integer clock (even for reused labels). | `SimpleExpr.check_iff`, `CheckKind.test_iff`, `Matrix.acyclic_iff`. No proof about the OCaml clock encoding or satisfiability. |
| `CatParser.undefined_expr`, `output`, `GenericModel.extract_execution` | Separately report `undefined_unless empty <ordinary-name>` and diagnostic `output` as pairs. UB uses the relation name (not the parsed `as` label). `raceFree` tests whether all reported UB relations are empty. | `Env.observe_iff` characterizes pair membership. Upstream extracts active events, filters kills/memops unless `g_display_memops_and_kills` (false at the pin), and removes pairs touching `initial_tid`. The caller supplies the latter two filters through `visible`; it does not affect ordinary checks. No Z3 model extraction, pair ordering or whole-program correspondence. |
| `CatParser.set`, `simple_expr`, `expr`, `instruction`, `load_file` | Typed AST, not a text parser. Only lets take outer `+` or `*`; constraints take simple expressions. No set-valued lets, generic UB constraints, or CAT `flag` instruction. | Whitespace, name spelling, precedence and left/right association are not enforced in the AST. Constructed ASTs can represent trees beyond the concrete grammar. Reports are in supplied order, not the loader's reverse accumulation order. |
| `runtime/bmc/rc11.cat` | [`RC11.program`](../../../Silmaril/Cerberus/Bmc/Cat/RC11/Defs.lean) includes `coh`, `atomic1`, `atomic2`, `acyclic psc as sc`, `sb_rf`, `undefined_unless empty race as racy`, both outputs, and `let __bmc_hb = hb`. | Checked by compiling the pinned parser in isolation and comparing its parsed AST and loader-prepared bindings to the Lean transcription by definitional equality. This is a fixture check, not parser correctness. |

[Latest active write for ordered one-slot executions](cerberus-bmc-ordered-slot.md) uses the existing local RC11 checks and the base witness checker. This is a semantic consequence of local acceptance with explicit order and footprint premises, not a new CAT transcription or an upstream parity result.

**Why out-of-bound binding cells are false upstream.**
[`not_related relation candidates contains`][not-related] filters the **second**
argument with `fun p -> not (contains p relation)`. In
[`mk_assertion`][mk-assertion], the locally named `candidates` (the product of
the two endpoint filters) is passed as **`relation`**, and `model.prod_actions`
(the full product of actions) as **`candidates`**. `find_rel` tests pair membership
by the two action IDs. Thus `not_rel` is the full product minus the filtered
product by action IDs, not the reverse difference; `mk_assertion` equates the
binding with `false` on those pairs. For example, with just a write `w` and read
`r` and a `W × R` bound, the candidate is `(w,r)` and the false equations cover
`(w,w)`, `(r,w)` and `(r,r)`. The same code constrains the reserved HB binding.
Primitive restrictions are separate: common `co` requires two writes and common
`well_formed_rf` requires an active read's selected source to be an active write.
Those restrictions do not substitute for a fresh ordinary binding's own false
equations. An equivalence proof still needs a correspondence between Lean indices,
OCaml action IDs and the Z3 event constants.

**Closure distinction.** The solver assertion for `x = e+` equates `x` with
`e ∪ (e ; x)` under guards; `e*` also includes identity. These are fixed-point
equations, not a leastness condition. For example, a base self-loop at `a`
allows the equation to admit a spurious `a → b` in the fixed point even when
there is no base path to `b`. C1 computes exact finite path closure instead.
`Report.consistent` only summarizes CAT constraints on a supplied environment;
Lean can inspect UB even for an inconsistent input, whereas upstream only
extracts from solver models. Neither result is a full checker equivalence.

## Running the checks

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.Cat.Thms +tests.cerberus.BmcCat
scripts/check-layout.sh
```

Public theorem headers: [`Cat/Thms.lean`](../../../Silmaril/Cerberus/Bmc/Cat/Thms.lean)
and [`Cat/Closure/Thms.lean`](../../../Silmaril/Cerberus/Bmc/Cat/Closure/Thms.lean).
The executable entry is `Program.run RC11.program env`; `Program.evalBindings`
can also expose the intermediate matrices for downstream uses. The
[CAT-to-SMT seam](cerberus-bmc-cat-smt.md) compiles the ordinary checks against
this finite environment; it does not construct the environment from C.

[`Cat/GuardedRecurrence/Thms.lean`](../../../Silmaril/Cerberus/Bmc/Cat/GuardedRecurrence/Thms.lean)
relates guarded left-step equations to this positive closure. For a fixed
active target, it needs equations at the active sources and a checked strict
rank on active step edges. Recursive calls advance the source rank; inactive
pivots cannot carry arbitrary cells into the closure. The regression also
shows why active equation coverage matters: an unconstrained active cell
can create a spurious path even when the rank check passes. This finite lemma
neither captures installed GenericModel equations nor checks a rank for an
upstream run.

[cat]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_cat.ml
[conc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml
[not-related]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L158-L173
[mk-assertion]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2383-L2394
[incremental]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4369-L4374
[rc11]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/runtime/bmc/rc11.cat
