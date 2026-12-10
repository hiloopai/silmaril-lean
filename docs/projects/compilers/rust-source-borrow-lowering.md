# Rust single-cell mutable trace fragment

This adapter lowers a straight-line Rust 2024 V1 source block (together with an
explicit list of free function items in the same term namespace) into an ordered
single-byte borrow plan and connects that plan to the landed
[Stacked Borrows][stacked] and [Tree Borrows][tree] single-location models.
The source AST interface is the one introduced by [#5715 at
`344fb756704c6ce4049aae3e93cc3338cd14199b`][syntax]. Paper citations and
artifact pins live in [Rust semantics coverage](rust-semantics-coverage.md).

## Source rules

- **Cell initialization.** The first statement must initialize the sole cell
  with `let mut x = e;` or `let mut x: u8 = e;`. The optional type annotation,
  when present, must be the non-raw primitive path `u8` with no type arguments
  (`isByteType`). Initialization supplies the model's initial `UInt8` payload
  and root tag (`0` in Stacked; `[]` in Tree).
- **Mutable borrows and reborrows.** A later `let r = &mut place;` (with
  optional `mut` on `r`, no type annotation, and a fresh local name) binds `r`
  as a reference and emits a mutable retag. A place is either the cell name `x`
  or `*r` for a previously bound reference `r`; grouping parentheses are
  accepted around places and reference names, while `*x`, bare `r` as a place,
  and `**r` are rejected with `.expectedPlace`. Local names are unique (no
  shadowing or rebinding: `.duplicateLocal`) and resolve by identifier text.
  Shared borrows (`&place`) are rejected with `.unsupportedBorrow`. An
  immutable reference binding (`let p = &mut x;`) can still write through `*p`.
- **Writes, reads, and no-op statements.** A statement `place = e;` emits a
  write of the byte evaluated from `e`. A place used as an expression statement
  or block tail emits a read. Explicit unit statements/tails (`();` / `()`),
  empty semicolons (`;`), and an absent block tail emit no action. Statements
  execute in source order and the block tail runs last. Grouping parentheses
  are not stripped around statement-level unit expressions, borrows, or
  assignments.
- **Closed byte operands and explicit `u8` identity calls.** `scalar` evaluates
  a byte operand as one of:
  - an unsuffixed ASCII decimal literal in `0..=255` (empty, non-digit, or
    `≥ 256` literals fail with `.invalidByteLiteral`),
  - a parenthesized byte operand, or
  - an explicitly instantiated unary identity call such as `(id::<u8>)(7)`.

### Explicit `u8` identity type-argument and rejection rules

Identity calls are intentionally narrow and purely syntactic:

- **Callee resolution.** After stripping grouping parentheses around the
  callee, it must be an unqualified path whose name is not shadowed by any
  local in scope (otherwise `.expectedIdentityCall`). Its identifier text must
  match *exactly one* `FnItem` in the supplied item list (`0` matches →
  `.unknownFunction`; `≥ 2` matches → `.ambiguousFunction`).
- **Declaration shape (`isIdentity`).** The resolved `FnItem` must have
  exactly one type parameter `[T]`, exactly one immutable term parameter
  `[v: T]` whose type path names `T` with no type arguments, an explicit return
  type path naming `T` with no type arguments, and a statement-free block body
  whose tail (after stripping grouping parentheses) is a path naming `v` with
  no type arguments. Any other signature or body fails with `.invalidIdentity`.
- **Type argument.** The callee path must carry *exactly one* explicit type
  argument satisfying `isByteType`, i.e., a non-raw `u8` path with no type
  arguments (`name.text == "u8" && !name.raw`). Missing type arguments
  (`id(1)`), extra type arguments (`id::<u8, u8>(1)`), non-`u8` or unresolved
  type arguments (`id::<u16>(1)`, `id::<T>(1)`), parameterized types, and raw
  `r#u8` all fail with `.expectedByteTypeArgument`.
- **Value operand and zero-action semantics.** The call must take exactly one
  value argument (otherwise `.expectedOneArgument`) and evaluate it recursively
  with `scalar`. The call returns that byte without emitting any borrow-model
  action (no call frame, protector, or retag). Because `scalar` accepts only
  closed byte expressions, reading a place (`x`, `*p`) as a write RHS or call
  argument is rejected with `.expectedByte`.
- **Error precedence.** Value arity (`[arg]`) is checked before
  `checkIdentityCall`, and `checkIdentityCall` (including the `u8` type
  argument check) runs before `scalar` evaluates `arg`. For example,
  `Fixtures.explicitInstantiation` (`(id::<T>)(x,)`) rejects with
  `.expectedByteTypeArgument` before reaching the non-byte operand `x`.

This is a source-to-trace rule set with local place and name checks—not a Rust
type checker, lifetime analyzer, or borrow checker. Type inference, type
aliases for `u8`, general function calls, allocation/deallocation, and shared
borrows are out of scope. In particular, derived plans can express action
orders that `rustc` would reject.

## Syntax-derived plan vs. admission vs. runtime faults

The adapter separates three distinct layers so source validation, model
admission, and dynamic borrow faults are never conflated:

1. **Syntax-derived plan (`Lowers` / `lower`).**
   [`Lowers`](../../../Silmaril/Languages/Rust/BorrowLowering/Defs.lean) is a
   syntax-directed relation on `(items, block, plan)` whose rules carry
   executable side conditions (`checkCellBinder`, `checkReferenceBinder`,
   `resolvePlace`, `scalar`).
   [`lower`](../../../Silmaril/Languages/Rust/BorrowLowering/Lower.lean) runs the
   same checks in one pass and returns either a source `Error` or a
   `{ plan // Lowers items block plan }` certificate. A derived `Plan` is
   well-formed in this syntax fragment, but may still be rejected by a model's
   action alphabet or fault during replay.
2. **Model admission (`toStacked` / `Plan.checkTree`).**
   - **Stacked Borrows** defines `StackedBorrows.AdmittedTrace` statically as
     tag-scope well-formedness (`admittedFrom 1`): every action refers to a tag
     strictly below the running `nextTag` counter (`0` for root, `1..` for
     planned retags). `toStacked` projects a derived plan and pairs the
     projected actions with a proof of `StackedBorrows.AdmittedTrace` via
     [`stacked_project_admitted`](../../../Silmaril/Languages/Rust/BorrowLowering/Thms.lean).
   - **Tree Borrows** defines `TreeBorrows.AdmittedTrace` dynamically as
     fault-free native replay (`∃ final observations, s.run actions = .ok (final, observations)`).
     `Plan.checkTree` runs `plan.replayTree` once and returns either the
     successful `(State × List Observation)` bundled with a proof of
     `TreeBorrows.AdmittedTrace`, or the native `TreeBorrows.Fault`.
3. **Runtime faults (`StackedBorrows.run` / `TreeBorrows.State.run`).**
   - In **Stacked Borrows**, an admitted trace can still fault at runtime with
     `Fault.noGrantingItem tag` when a previously issued tag was popped from
     the borrow stack by an intervening write or retag (for example, writing
     through a parent after reborrowing a child and then writing through the
     child, or writing through an older sibling reborrow). `StackedBorrows.run`
     stops at the first fault and preserves the prefix of observations emitted
     before that fault.
   - In **Tree Borrows**, admission and fault-free execution coincide
     ([`tree_admitted_iff`](../../../Silmaril/Languages/Rust/BorrowLowering/Thms.lean)).
     A failing replay returns the model's `TreeBorrows.Fault` (for example,
     `permissionDenied [1, 2] .disabled`) and discards prefix observations.

## Span and scope evidence

- **Span evidence.** `Plan.span` records `Block.span`. Each `LocatedAction`
  carries the span of its causing expression: `borrowSpan` for `&mut place`,
  `assignSpan` for `place = rhs`, and `place.span` for a statement or tail
  read. Every lowering or Stacked-projection failure returns `Error { kind, span }`
  naming the offending AST span (such as the shared borrow, the invalid type
  argument, or the unsupported read expression). Spans are opaque annotations:
  the adapter accepts synthetic fixture spans (e.g. `⟨0, 0⟩`), does not
  validate byte offsets against source text, and does not map native replay
  faults (`StackedBorrows.Fault`, `TreeBorrows.Fault`) back to source spans.
- **Scope evidence.** `Context` tracks unique local bindings (`cell` vs.
  `reference tag`) and a monotonic `nextTag : Nat` starting at `1`.
  [`Admission.lean`](../../../Silmaril/Proofs/Languages/Rust/BorrowLowering/Admission.lean)
  proves that `Scoped ctx` (`0 < ctx.nextTag` and every bound reference's last
  tag index `< ctx.nextTag`) holds for `Context.initial`, is preserved by
  `Context.bindReference`, and implies `StackedBorrows.admittedFrom ctx.nextTag stacked = true`
  for every successful Stacked projection of a `Body` derivation.

## Stacked write/retag vs. read rejection

`LocatedAction.projectStacked` maps planned Tree actions into the pinned
Stacked Borrows alphabet:

- `.retag parent .mutable` → `.ok (.retag (parent.getLastD 0))`
- `.write via value` → `.ok (.write (via.getLastD 0) (Int.ofNat value.toNat))`
- any other action (specifically explicit `.read via`, as well as `.retag _ .shared`)
  → `.error ⟨.unsupportedStackedAction, entry.span⟩`.

Because the pinned `StackedBorrows.Action` type contains only default mutable
retags and whole-cell writes—excluding explicit reads—any plan containing a
statement or tail read is rejected during projection at the read expression's
span. For example, `Fixtures.borrowWriteRead`
(`{ let mut x = 0; let p = &mut x; *p = 1; *p }`) lowers and succeeds under
Tree Borrows, rejects at Stacked projection with
`⟨.unsupportedStackedAction, ⟨41, 43⟩⟩` (the `*p` tail span), and succeeds
under Stacked once the tail read is removed (`withoutTail Fixtures.borrowWriteRead`).

The two models also diverge dynamically on the same admitted write/retag plan:
in `siblingWrite` (reborrowing `&mut x` as `p` then `q`, then writing `*p`),
Tree Borrows succeeds (`p` transitions from `Reserved` to `Unique` while `q`
becomes `Disabled`), whereas Stacked Borrows admits the trace statically and
then faults at runtime with `noGrantingItem 1` because retagging `q` from root
`0` popped `1` off the stack.

## Tree native admission

Each planned mutable retag constructs `ctx.fresh parent = parent ++ [ctx.nextTag]`.
Because `TreeBorrows.State.initial` starts with one root entry `([], .unique)`
and each successful `.retag` appends one entry without removing any entry,
`parent ++ [ctx.nextTag]` matches `TreeBorrows.State.step`'s fresh-child path
`parent ++ [s.permissions.length]` on every successful prefix.

`Plan.checkTree` replays `plan.treeInitial.run plan.treeActions` once and
certifies `TreeBorrows.AdmittedTrace` on `.ok`, or surfaces the native
`TreeBorrows.Fault` on `.error`. `tree_admitted_iff` states the exact
iff characterization. Under Lean's module system,
`Silmaril.Proofs.Languages.Rust.BorrowLowering.Admission` uses
`import all Silmaril.Semantics.Rust.TreeBorrows.Defs` solely to unfold the
public `TreeBorrows.Tag.root` and `TreeBorrows.AdmittedTrace` definitions
without modifying `TreeBorrows.Defs`.

## Claims and remaining C4 follow-up work

This increment proves three properties under the repository's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Syntax-directed derivability:** `lower` produces a `Lowers` derivation.
2. **Stacked tag-scope admission:** `stacked_project_admitted` proves
   `StackedBorrows.AdmittedTrace` for every successful Stacked projection of a
   `Lowers` derivation.
3. **Tree native admission criterion:** `tree_admitted_iff` characterizes
   `TreeBorrows.AdmittedTrace` by native replay success.

The following work remains outside this increment:

- **RustBelt `Cell` primitive calls and handles.** The landed
  [RustBelt `Cell` model][rustbelt] models sequential `Cell<i32>` vs. ordinary
  shared `BitVec 32` slots (`Cell::new` / `get` / `set` style operations).
  Lowering Rust source syntax to that model requires a resolved primitive-call
  or typed-import boundary for `Cell` constructors, methods, handles, and
  interior-mutability types—none of which is modeled by this single-byte
  mutable-borrow fragment.
- **Shared ActionScript / RVSDG IR wiring.** Connecting this source adapter
  and future RustBelt `Cell` primitive imports to the
  [typed-import institution](rvsdg/semantics/rvsdg-import-institution.md) and
  the [shared action-script/RVSDG lowering](rvsdg/semantics/rvsdg-action-script.md)
  remains C4 follow-up work.
- **Semantic preservation and cross-model theorems.** Cross-model equivalence
  or refinement between Stacked and Tree Borrows, Rust/MIR semantic
  preservation, and paper-model adequacy are separate obligations.

## Checks

Build the adapter, syntax fixtures, and existing model checks with warnings as
errors under the pinned toolchain (`lean-toolchain`):

```sh
lake build --wfail +Silmaril.Languages.Rust.BorrowLowering.Checks \
  +Silmaril.Languages.Rust.Syntax.Checks \
  +Silmaril.Semantics.Rust.StackedBorrows.Tests \
  +Silmaril.Semantics.Rust.TreeBorrows.Checks
```

Run repository layout checks and kernel replay on the five new modules:

```sh
scripts/check-layout.sh
for m in \
  Silmaril.Languages.Rust.BorrowLowering.Defs \
  Silmaril.Proofs.Languages.Rust.BorrowLowering.Admission \
  Silmaril.Languages.Rust.BorrowLowering.Thms \
  Silmaril.Languages.Rust.BorrowLowering.Lower \
  Silmaril.Languages.Rust.BorrowLowering.Checks; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```

The 28 `#guard` checks in
[`Checks.lean`](../../../Silmaril/Languages/Rust/BorrowLowering/Checks.lean) cover
the original `Fixtures.borrowWriteRead` AST and its exact expression spans,
Stacked's read rejection and successful write-only prefix, root cell reads and
writes with `: u8`, both nested-write orders (including Stacked static
admission followed by runtime fault), the sibling reborrow that succeeds in
Tree and faults in Stacked, scope/shape/byte-range rejections, and the identity
call's resolution, explicit `u8` (including raw `r#u8` rejection), arity,
closed-operand, shadowing, and body restrictions.

[syntax]: https://github.com/hiloopai/silmaril-lean/commit/344fb756704c6ce4049aae3e93cc3338cd14199b
[stacked]: https://github.com/hiloopai/silmaril-lean/pull/5644
[tree]: https://github.com/hiloopai/silmaril-lean/pull/5645
[rustbelt]: https://github.com/hiloopai/silmaril-lean/pull/5646
