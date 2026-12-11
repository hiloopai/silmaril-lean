# Alpha-renaming a LET binder under prime

Import `Silmaril.Logic.Temporal.TLA.AlphaRenaming.Thms`. This is the first
slice of row 14 of the [semantic coverage ledger](tla-semantic-coverage.md#dependency-ordered-backlog):
renaming a lexical `LET` binder preserves resolution and lowered satisfaction.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/AlphaRenaming.lean) ·
[Fixture and controls](../../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Examples.lean) ·
[SANY oracle](../../../scripts/tla-alpha-renaming/check.py)

```tla
---- MODULE LetPrime ----
VARIABLES x, u
Next == (LET y == x IN y = u)' /\ x # u
====
```

The LET is under the prime, so its definition is read at the target state,
while `x # u` reads the source state: `Next` means `x' = u' ∧ x ≠ u`. The fresh
rename `y ↦ w` gives `(LET w == x IN w = u)' /\ x # u`.

## Reference semantics

- *Specifying Systems* §§17.3 and 17.5.2, the sections the ledger cites for
  lexical names: a definition or declaration may not reuse a name that already
  has a meaning in its context. A capturing or shadowing rename is therefore an
  error, not a change of meaning.
- §§17.4 and 17.5.3 (definitions and LET) and §16.2.3 (prime): a `LET`
  definition is expanded at its use, and `e'` evaluates `e` with every variable
  read in the next state. Under the prime, the expanded `y` reads `x'`.
  [Pinned book](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=335)
- Pinned SANY at `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c` accepts the
  original and the fresh rename and gives `Next` level 2. It reports
  `Multiply-defined symbol` for the renames to `u` and `x`, and
  `Unknown operator` for a rename of the binder alone.

## Scope of the theorems

The compiled resolver and lowering are `partial` and private, so the kernel
cannot unfold them. `Defs` gives a total, kernel-visible account of what they do
on one fragment, which the theorems are about:

- `Expr`/`Spec`: `VARIABLES v₁, …, vₙ` and one nullary definition whose body
  uses names, prime, `=`, `#`, `/\` and single nullary `LET` declarations.
  `Spec.toSurface` builds the `Surface.Module` the parser produces for it.
- `Spec.resolve` produces the root module's binding records and reference
  table as `CheckedModule` stores them, with the resolver's sites, identities
  and `conflictingName`/`unknownName` diagnostics.
- `Spec.lower` produces the `DataElab.Term` that `Endpoints.lowerAction`
  produces: a flexible read per variable, a LET use expanded to its definition
  lowered at its home site, and the prime node's site.
- `Spec.rename new site` renames the LET binder declared at `site`, and its
  uses in the LET body. `Spec.Fresh spec new` requires `new` to be neither a
  variable, the definition, a reserved built-in nor declared by any LET.

| Theorem | Statement |
| --- | --- |
| `Expr.resolve_rename` | In any scope where `new` is unbound and below any path, renaming keeps every use and its declaration identity and respells only the binding at that site. |
| `Expr.resolve_capture` | If `new` is bound at the declaration, the renamed LET fails there with `conflictingName`. |
| `Spec.resolve_rename` | For a resolved module and a fresh `new`, the renamed module resolves to the same reference table and the same binding records with one respelled. |
| `Spec.lower_rename` | Under the same premises, the renamed module lowers to the same term. |
| `Spec.eval_rename` | The two lowered terms take the same value under every data and Boolean interpretation, rigid and source assignment, target assignment and witness assignment. |

The proofs carry a scope relation (`ScopeRel`) and an environment relation
(`EnvRel`) through the traversal. Identities are declaration sites, so they do
not depend on spellings. A name in scope cannot be redeclared below it
(`declares_of_resolve`), which keeps a renamed use from being captured.

## Fixture evidence

**Compiled** at elaboration time: parsing, `resolveWith .levelSyntax` and
`Endpoints.lowerAction` on eight source texts. `by_elab` quotes the parse
(only fragment forms are quoted), the root's bindings and references or the
diagnostic, and the lowered action.

**Kernel**:

- `parsed_*`: each quoted parse is `Spec.toSurface` of a fragment term, by
  `rfl`. `original.rename "w" letSite = some fresh`.
- `resolved_*` and `action_*`: each quoted resolution and lowering is
  `Spec.resolve` or `Spec.lower` of that term, by `rfl`.
- `fresh_resolution`: the renamed module's compiled table is the original's
  with the LET binding respelled `w`. `fresh_references`: the reference tables
  are equal. Both use `Spec.resolve_rename`.
- `fresh_eval`: the two compiled `CheckedAction`s have the same value at every
  `EndpointValuation`, by `Spec.lower_rename`.
- `original_holds`: over arbitrary endpoints, the action holds iff
  `target x = target u` and `source x ≠ source u`.

**Controls**:

- The capturing rename `(LET u == x IN u = u)'` and the shadowing rename
  `(LET x == x IN x = u)'` fail with `conflictingName` at the LET declaration,
  in the compiled resolver and in `Spec.resolve`. Neither name is fresh.
- The binder-only rename `(LET w == x IN y = u)'` fails with `unknownName y`.
- The capture reading `(LET y == x IN y = y)'` holds when the target values of
  `x` and `u` differ and the source values differ, where the original fails.
- The current-state reading `(LET y == x IN y' = u)` fails when `x` and `u`
  move to a common new value, where the original holds.
- The unprimed `(LET y == x IN y = u)` is rejected by the action selector as
  state level.
- Changing any quoted target (another fragment term, another diagnostic
  identity, another lowered module) fails the `rfl` checks. The axiom audit
  allows only `propext`, `Classical.choice` and `Quot.sound` and checks that
  `fresh_resolution` and `fresh_eval` use the general theorems.

## Limits

- The kernel does not see the source text, the parser, the resolver or the
  lowering. It checks their quoted outputs on these fixtures. Agreement of the
  compiled passes with `Spec.resolve` and `Spec.lower` on other modules is not
  proved.
- The fragment has no operator parameters, LET groups, bound variables,
  `CONSTANT`s, INSTANCE, other operators or levels other than the ones above.
  `Spec.Fresh` is global, so it is stronger than the resolver needs: it also
  excludes renaming a LET binder to the enclosing definition's name, which the
  resolver keeps out of the body's scope.
- The lexical hidden coordinate through INSTANCE, the second case named by row
  14, is the [next section](#hidden-binder-through-instance). A
  pass-to-reference denotation theorem for the whole admitted language is open.

## Checks

```sh
lake build --wfail Silmaril.Logic.Temporal.TLA.AlphaRenaming.Examples
python3 -I scripts/tla-alpha-renaming/check.py
python3 -I scripts/tla-alpha-renaming/check.py --sany
```

`--sany` builds pinned SANY with a JDK and Ant, as in the
[parser oracle](tla-parser.md#validation-and-provenance), and compares the
eight verdicts and `Next`'s level in the accepted modules.

## Hidden binder through INSTANCE

Import `Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Thms`. This is the
second slice of row 14: a hidden flexible binder (`\EE` or `\AA`) in a home
definition, replayed by a host whose WITH replacement is a host variable or
constant. The replacement may be spelled like the binder.
[Definitions](../../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Hidden/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Hidden/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/AlphaRenaming/Hidden.lean) ·
[Fixture and controls](../../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Hidden/Examples.lean) ·
[SANY oracle](../../../scripts/tla-alpha-renaming/check_hidden.py)

```tla
---- MODULE HiddenHome ----
VARIABLE x
NoDelay == \AA h : (h = FALSE /\ [][h = TRUE /\ h' = FALSE]_x) => [](x = TRUE)
====

---- MODULE HiddenHostVar ----
VARIABLE h
I == INSTANCE HiddenHome WITH x <- h
Bound == I!NoDelay
====
```

`HiddenHostConst` is the same host with `CONSTANT h`. A hidden `h` that starts
FALSE allows `x` to change only on a step where `h` falls from TRUE to FALSE.
The witnesses range over stutter-equivalent extensions, so a fall can always
be inserted, and `NoDelay` holds exactly when `x` is always TRUE.

### Reference semantics

- *Specifying Systems* §16.2.4: `\EE x : F` holds on `σ` iff `F` holds on some
  `τ` with `σ ∼ₓ τ`, equal up to stuttering except at `x`, and `\AA x : F` is
  `~\EE x : ~F` ([book p. 315](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=333)).
- §17.8: instantiation is substitution that avoids variable capture by alpha
  conversion ([p. 335](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=353)),
  and it distributes over `\EE` and `\AA` because their binders are explicit
  ([p. 337](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=355)).
  Substituting `h` for `x` in `NoDelay` therefore renames the binder apart. The
  text it would produce, `\AA h : … => [](h = TRUE)` in a module that
  declares `h`, is illegal.
- Pinned SANY at `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c` gives `NoDelay`
  and both hosts' `Bound` level 3, with the binder spelled `h` or `k`. It
  reports `Multiply-defined symbol` for the binder respelled `x` in the home
  and for the captured host text.

### Three kinds of rename

- **Source spelling** (`Fml.rename`, `Fml.renameBinder`): respell the binder
  and its free uses in the home text. `Fml.names` lists every spelling that
  occurs.
- **Declaration identity**: the resolver identifies the binder by its
  declaration site `.declared ⟨home, path ++ [.binder 0]⟩`, whatever its
  spelling. `Fml.lower` takes that choice as a parameter `coord`.
- **Private target coordinate**: the lowered `Form.flexQuant` reads the binder
  at the coordinate that `extendState` adds. Any coordinate apart from the
  flexible coordinates of the other spellings in scope (`Fml.Admissible`) gives
  the same formula.

### Scope of the theorems

`Defs` gives total, kernel-visible definitions for one fragment: data with
names, `TRUE`, `FALSE`, prime and `=`; steps with `/\`; formulas with state
predicates, `/\`, `=>`, `[]F`, `[][A]_e`, `\EE` and `\AA`. `Spec.toSurface` builds
the parser's tree. `Env` maps each spelling to a host reference, either a
flexible read (a variable, or a replacement by a host variable) or a rigid read
(a replacement by a host constant). `Fml.lower` builds the `Form` that
`DataElab.Temporal.lowerFormula` builds, with the home sites. `Fml.denote` is
the reference formula. It uses spellings, not `BindingId`s, and a hidden binder
updates the valuation at its spelling on the Core state extension.

| Theorem | Statement |
| --- | --- |
| `Fml.lower_toFormulaIn` | For an admissible lowering, the lowered formula is, as a Core `Formula`, `Fml.denote` at the valuation the environment induces, in every interpretation, rigid and witness assignment and state space. |
| `Fml.lower_reindex` | Two admissible coordinate choices give the same Core formula. |
| `Fml.lower_renameBinder` | Respelling the binder and its free uses to a spelling that does not occur in the body gives the same lowered `Form`. |
| `Fml.admissible_declared` | Declaration-site coordinates are admissible when every flexible reference into the home module is to a site no deeper than the definition, in particular when the replacements are host declarations. |
| `Fml.denote_map` | The reference formula commutes with a state map. At each hidden binder this is the Core law `hide_map_iff`. |
| `Fml.lower_instance` | If each host reference reads at `s` what the home reference reads at `g s`, the replay holds on `σ` iff the home formula holds on `σ.map g`. |

### Fixture evidence

**Compiled** at elaboration time: parsing, `resolveWith .instanceSyntax` and
`lowerFormula` with the `universalReplay` opt-in. `by_elab` quotes the parsed
home with the binder spelled `h`, `k` and `x`, and the lowered `Bound` of
`HiddenHostVar` over both spellings, `Bound` of `HiddenHostConst`, and the home
`NoDelay` alone.

**Kernel**:

- `parsed_*`: each parsed home is `Spec.toSurface` of a fragment term, by `rfl`.
- `lowered_*`: each compiled formula is `Fml.lower` of the home body with the
  WITH environment and `coord := .declared`, by `rfl`. The variable replay
  reads `x` as the flexible host `h`, and the constant replay as the rigid
  host `h`. In both, the binder is `HiddenHome`'s site `[.unit 1, .body, .binder 0]`.
- `renamed_eq`: the replay of the home with the binder spelled `k` equals the
  original replay, by `Fml.lower_renameBinder`.
- `bound_toFormula`: the compiled replay is the reference formula, by
  `Fml.lower_toFormulaIn` and `Fml.admissible_declared`.
- For every value type and interpretation: `bound_iff` and `renamed_iff`, the
  variable replay holds iff the host `h` is always TRUE. `const_iff`, the
  constant replay holds iff the constant `h` is TRUE. `home_iff`, `NoDelay`
  holds iff `x` is always TRUE. The proof of `body_all_iff` inserts a stutter
  step for each fall.
- `bound_iff_home` and `const_iff_home`: each replay is the home `NoDelay` on
  the image of the substitution's state map, by `Fml.lower_instance`.
- `bound_reindex`: every admissible hidden coordinate gives the compiled
  replay's formula.

**Controls**:

- Capture: putting the binder on the host `h` coordinate is not admissible
  (`captured_not_admissible`). By `rfl`, that lowering is the admissible
  lowering of the aliased home `\AA x : …`, which fails on every behavior
  (`captured_never`). `Bound` holds where every variable is always TRUE, and the
  captured lowering does not (`bound_and_not_captured`).
- Alias: the compiled resolver rejects the home binder respelled `x` with
  `conflictingName` at the binder against the variable `x`. `x` occurs in the
  body, so `Fml.lower_renameBinder` does not apply.
- The compiled resolver rejects the captured host text with `conflictingName`
  at the binder against the host `h`. Without `universalReplay`, both replays
  are rejected as an unsupported instance binding.
- Changing a quoted output (another site, coordinate, reference kind or
  spelling) fails the `rfl` checks. The axiom audit allows only `propext`,
  `Classical.choice` and `Quot.sound`, transitively. It also checks that
  `renamed_eq`, `bound_toFormula`, `bound_iff_home`, `bound_reindex` and
  `admissible_var` use the general theorems.

### Limits

- The kernel does not see the parser, the resolver or the lowering. It checks
  their quoted outputs on these fixtures. Agreement of the compiled passes with
  `Spec.toSurface` and `Fml.lower` on other modules is not proved.
- The fragment has one definition, single-name binders, replacements by host
  names only, and no operator parameters, LET, rigid quantifiers, ENABLED,
  fairness or other operators. `Fml.Admissible` asks every spelling other than
  the binder to avoid the hidden coordinate, which is stronger than avoiding
  only the free spellings of the body.
- The fixture is `\AA`. `\EE` is covered by the general theorems, but has no
  compiled fixture here. The parsed `\EE` replay is in the
  [instance denotation](tla-instance-denotation.md#temporal-formulas).
- Pinned TLC rejects a replayed `\AA` or `\EE` as a temporal formula it cannot
  handle ([TLC probe](tla-data-temporal.md#aa-under-instance)), so no TLC run is
  claimed.

### Checks

```sh
lake build --wfail Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Examples
python3 -I scripts/tla-alpha-renaming/check_hidden.py
python3 -I scripts/tla-alpha-renaming/check_hidden.py --sany
```

`--sany` builds pinned SANY with a JDK and Ant and compares the seven verdicts
and levels.
