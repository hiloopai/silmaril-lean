# ACL2 8.7 mutual list recursion: SIL-EVENS and SIL-ODDS

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver.

## The samples

`tests/logic/acl2/recursion-mutual-samples.lsp` admits one synthetic
`MUTUAL-RECURSION` block. Both members are unary, guarded by
`(TRUE-LISTP X)` and declared `:verify-guards t`. Each calls the other on
`(CDR X)`:

```lisp
(sil-evens x) = (if (endp x) 'nil (cons (car x) (sil-odds (cdr x))))
(sil-odds x)  = (if (endp x) 'nil (sil-evens (cdr x)))
```

ACL2 admits both members with measure `(ACL2-COUNT X)` and verifies their
guards. Both are `:common-lisp-compliant`.

The export records, for each member:
- formals, measure, guard and translated body;
- symbol class;
- ACL2's guard conjecture after `:limited` simplification.

It also records the guards and logical bodies of ENDP, CAR, CDR,
TRUE-LISTP and LISTP.

### The edited clique

The samples also submit an edited copy of the block. In it,
`SIL-ODDS-STUCK` calls `SIL-EVENS-STUCK` on `X` itself rather than on
`(CDR X)`, so that cross call drops the decrease.

ACL2 8.7 rejects the event. Neither function is defined afterwards, and the
export records `(NIL NIL)` from `function-symbolp`. That pair is the pinned
evidence.

The export run's transcript, which is not pinned, gives the reason: "No
:MEASURE was supplied with the definition of SIL-ODDS-STUCK. Our heuristics
for guessing one have not made any suggestions."

The rejected event has no ACL2 translation. The generator quotes its bare
`NIL`; every other form in it is already translated syntax.

The fixture is pinned by SHA-256
`129ac8b42b129bdfe4f52abd724f00137a0df9144fbe89e512b63415b765e00f`.
Two exports were byte-identical.

## Existing mutual coverage

- **`Silmaril/Logic/ACL2/Recursive/Tests.lean`:** admits a synthetic
  two-member block (SILMARIL-LEFT and SILMARIL-RIGHT) with different arities
  and measure positions. It also checks computations across the mutual calls
  and rejects malformed certificates. Its recursive IR is hand-written, with
  no translated source, guards or ACL2 export.
- **`Silmaril/Logic/ACL2/NatListMeasure/Tests.lean`:** checks measure
  decreases for the measure terms of an ACL2 mutual block. It does not
  lower bodies.

This example is the first to take an ACL2-exported mutual block through the
shared lowering. It adds source equations and guard closure across member
symbols.

## What the Lean side proves (`RecursiveMutual/Upstream`)

There is no new IR, lowering, evaluator or certificate format.

### Admission

The shared list-profile lowering (`Translated.Recursive.lowerBody`) lowers
both checked bodies into one two-member `Recursive.Block`. The block's
`body` selects by member symbol. Two per-member CDR certificates are
accepted (`accepted`):
- `.ite (.apply [.base, .cdr 0]) .base` for SIL-EVENS;
- `.ite (.cdr 0) .base` for SIL-ODDS.

`OrdinalAdmission` admits the block with the ACL2-COUNT-style CDR size
(`terminates`). `evensTotal` and `oddsTotal` interpret the two members.

### Source equations

`evens_equation` and `odds_equation` give the checked translated body of
each member, evaluated under the source interpretation, equal to that
member's admitted value. Both come from the generic
`Translated.Recursive.lowerBodyWith_sound` (#8135), with:
- the list-profile `laws`;
- one `memberLaw` covering both symbols;
- `Terminates.interpret_unfold`.

### Guards

- **Verification:** `evens_verified` and `odds_verified` check each body's
  guard obligation from `(TRUE-LISTP X)`.
- **Agreement:** guarded execution of each body, run once, returns the
  admitted value on proper lists (`evens_guarded`, `odds_guarded`). This
  uses `RecursiveGuards.guarded_agrees`.

### Guard closure across members

- **`member_guard_iff`:** the source guard table's guard of the member
  symbol at an activation is `(TRUE-LISTP X)`, for both members.
- **`mutual_step`:** a guarded activation of either member sends the guard
  to all its activations, including those of the other member. It comes
  from the generic bridge `Translated.Recursive.lowerBodyWith_guards`
  (#8153) and the member's checked obligation. It is not assumed per
  definition.
- **`mutual_activations`:** from a guarded call of either member, every
  activation reached (`Recursive.Block.Reaches`, #8143) is guarded. At an
  SIL-EVENS or SIL-ODDS activation, guarded execution of that member's body
  (run once) returns the activation's admitted interpretation.
- **`mutual_activations_wf`:** no chain of activations is infinite.
- **`evens_activates_odds`:** a concrete cross-member activation. SIL-EVENS
  on `(1 2)` activates SIL-ODDS on `(2)`.

### The edited clique: two separate results

- **Lean's checker** (`stuck_rejected`):
  - both edited bodies lower through the same shared lowering;
  - SIL-EVENS-STUCK's body is accepted by SIL-EVENS's certificate;
  - for every measure argument, no certificate accepts SIL-ODDS-STUCK's
    body. Its cross call passes `X`, and a CDR certificate accepts only
    `(CDR X)` under a `(CONSP X)` fact. So no block certificate for the
    edited clique is accepted.
- **ACL2's pinned outcome:** recorded as `evensStuckAdmitted = false` and
  `oddsStuckAdmitted = false`, from the export. The Lean theorem restates
  these generated constants and does not derive them.

The two agree here, but neither is derived from the other. The certificate
checker is sufficient, not complete. Its rejection of a particular
certificate shape is not a claim about ACL2's measure heuristics.

### Model assumptions

- ENDP, CAR, CDR, CONSP, NOT, EQ, LISTP and TRUE-LISTP are supplied object
  functions.
  - The guards of ENDP, CAR and CDR are this fixture's exported guards
    (`guard_table`): each is lowered and evaluated under the same
    interpretation.
  - TRUE-LISTP, the members' guard, and LISTP satisfy this fixture's
    exported logical bodies (`callee_bodies`).
  - These exported terms are byte-identical to the SIL-COPY fixture's, so
    the proofs are SIL-COPY's, restated for this fixture.
  - ENDP is `(not (consp x))`. Its exported body `(ATOM X)` is not checked
    here, because ATOM is not in this signature; the pinned BINARY-APPEND
    export checks that chain.
- SIL-EVENS and SIL-ODDS are guarded by `(TRUE-LISTP X)` and interpreted by
  the admitted block.
- The stuck names are declared only so that the edited bodies lower. They
  have no semantics.

### Not covered

- **ACL2's clauses:** the exported guard-conjecture clauses are generated
  but not checked against the interpretation. Each member has three
  clauses, textually identical to SIL-COPY's. The third, `(NOT (TRUE-LISTP X))
  ∨ (ENDP X) ∨ (TRUE-LISTP (CDR X))`, is the cross call's guard.
  SIL-COPY replays its clauses (`copy_clauses`) with `clauseHolds`, a
  helper local to that example; there is no shared clause API. Replaying
  them here would need that helper moved into a shared header or copied.
  This change does neither; `evens_verified` and `odds_verified` check the
  checker's own obligations instead.
- **Full semantics:** a fully recursive guarded execution semantics is not
  defined.
- **Larger blocks:** blocks with members of different arities or
  non-CDR measures are not covered.

## Entering the world interface in one checked step (`Upstream/Book.lean`)

"One step" here means one checked `World.Extension`: the members are added
together by a single `Block.extendWorld`. It is not a `Book`/`Event`
constructor, and `Event` and `Book` are unchanged.

### Where the existing interface stops

- **`Event` and `Book`** (`Books/Defs.lean`) have only `defun`, which is
  non-recursive (`World.define`), and `defthm`. A recursive block cannot be an
  entry of a `Book`.
- **`Block.extendWorld`** (`Recursive/Institution/Defs.lean`) adds every member
  of a block in one `World.Extension`. It composes with a following book
  through `World.Extension.comp`, but it takes any `Block`, with no admission
  evidence.
- **Admission gating:** before this change it existed only in
  `PackageRecursive.Admitted` (`ProofFormats/ACL2/Packages/Recursive`). That
  type is singleton by construction (`members source` declares one name) and
  has its own reader and lowering over `ResolvedDatum`.

#8162's block needs no conversion. The shared lowering targets
`listProfile.old = Signature.empty`, which is `World.initial.signature`.

### The adapter

`Recursive.AdmittedBlock W` (`Recursive/Admitted`) pairs a block with two
pieces of evidence:
- **Theorem-name freshness** for every member (`TheoremNamesFresh`).
  Function-name freshness is already part of `Block` (`Block.fresh`).
- **Acceptance:** a measure argument and block certificate accepted for every
  member (`BlockCertificate.Accepted` quantifies over every member symbol).

Its `world` is `Block.extendWorld`. Its theorems reuse existing proofs:
- `terminates` comes from `BlockCertificate.terminates`;
- `models` comes from `modelBy_models`;
- `checked` comes from `extendWorld_checked`;
- `book_expand` comes from `Book.expand`.

There is no new reader, lowering, evaluator, certificate or `Event`
constructor.

Requirements and limits:
- **`CdrSize`:** `terminates`, `models` and `book_expand` need a `CdrSize` for
  the carrier, because certificates check CDR decreases only. This example
  uses `objectCdrSize`. Input-world models without one get no expansion from
  this adapter.
- **No guard table:** worlds have no guard table, and the adapter carries no
  guard evidence.
- **Later worlds:** the block must already be a `Block W.signature`. To use a
  block lowered over an earlier signature, move it with `Block.mapOld` (see
  "After a preceding book").

### SIL-EVENS and SIL-ODDS

- **`admitted`:** #8162's block, measure argument, certificate and
  `accepted`.
- **`atomic`:** neither name is in the initial world, and both are in
  `mutualWorld`, the single extension. `equations_mem` puts both defining
  equations in that world.
- **`worldModel_interpret` and `worldModel_reduct`:** the world model is the
  intended admitted interpretation. It interprets SIL-EVENS and SIL-ODDS by
  #8162's `evensTotal` and `oddsTotal` (by `rfl`). Its reduct to the initial
  signature is the initial model.
- **`world_models`:** that interpretation is a model of `mutualWorld`.
- **`world_guarded`:** in that model, each member's value on a proper list is
  what guarded execution of its translated body, run once, returns.
  - This is single-body agreement: `evens_guarded` and `odds_guarded`, via
    `RecursiveGuards.guarded_agrees`.
  - It does not use the activation closure (`mutual_activations`) or the
    guard bridge `lowerBodyWith_guards`.
  - The world has no guard table, so guards stay with the translated
    interpretation.

### A following toy book

The book contains:

```lisp
(defun sil-skip (x) (sil-odds (cons nil x)))
(defthm sil-skip-is-sil-evens (equal (sil-skip x) (sil-evens x)))
```

`skipEvensProof` derives the theorem from SIL-SKIP's definition and the
block's SIL-ODDS equation, carried into the new world by `equations_map`. It
uses the core rules `subst`, `congr`, `conspCons`, `cdrCons` and `ifTruth`.

`skipEvens_from_equations` restates the derivation from the expanded world's
defining equations alone. No named theorem is assumed.

The development from the initial world (`development`) is checked
(`development_checked`). It has a model whose reduct along the book's
extension is `worldModel`, the admitted interpretation (`development_model`).

### The rejected edit (scoped to this adapter and these lowered bodies)

- **`stuck_not_admitted`:** no `AdmittedBlock` over the initial world has the
  edited block. Its certificate would have to accept SIL-ODDS-STUCK's body,
  which `stuck_rejected` rules out.
- **`stuck_members_alone`:** neither edited member lowers alone through the
  shared lowering. Each body calls the other, which is then neither a member
  nor in `Signature.empty`.
- **Conclusion:** these translated edited bodies give no `AdmittedBlock`
  world, with one name or both.
- **What this does not show:**
  - The bare `Block.extendWorld` API remains ungated. It still builds an
    unadmitted extension from the edited block (an `example` in
    `Tests.lean`).
  - A hand-written one-member block, or bodies not produced by the shared
    lowering, are not ruled out.

## After a preceding book (`Upstream/After.lean`)

### Weakening a block (`Recursive/Transport`)

`Body.mapOld σ` maps a body's old-world terms along a signature inclusion
`σ : S ⟶ T`: its tests, base terms, contexts and call arguments. Member calls
are left unchanged.

- **No renaming:** signature arrows are name-preserving inclusions, so the
  map cannot merge names.
- **Collision condition:** `Block.mapOld` requires the members to be fresh in
  `T` (`MembersFreshIn`), since `T` may declare names `S` does not.
  Theorem-name freshness in the later world remains `AdmittedBlock`'s
  condition.
- **Induced arrow:** `Block.mapOldHom` includes the old block's signature in
  the moved block's.
- **Relation to AppendToNil:** `ProofFormats/ACL2/AppendToNil/Defs.lean`
  has a private `mapOld` whose definition is clause-for-clause the same. It
  predates this module and is not refactored here. It builds its moved block
  inline, with its own freshness proof and no commuting theorems, and proves
  the moved block's termination directly.

Commuting theorems:
- **Terms and equations:** `Body.toTerm_mapOld` and `Block.equation_mapOld`.
  The moved term or equation is the original one, mapped along `mapOldHom`.
- **Evaluation:** `Body.callsSatisfy_mapOld` and `Body.evalWith_mapOld`. In a
  model of `T`, the moved body makes the same calls and returns the same value
  as the original in the reduct along `σ`.
- **Blocks:** `Block.terminatesBy_mapOld` and `Block.interpretBy_mapOld`
  lift this to the whole block. `Block.modelBy_mapOld_reduct` shows the moved
  block's model, restricted along `mapOldHom`, is the original block's model
  over the reduct.

### SIL-EVENS and SIL-ODDS after `(defun sil-pair (x) (cons x x))`

- **Preceding book:** `prefixBook` defines the unrelated SIL-PAIR, giving
  `prefixWorld`.
- **Moving the block:** #8162's block is moved along the initial world's
  inclusion into `prefixWorld` (`blockAfter`).
  - `membersFresh` checks the collision condition: neither member is
    SIL-PAIR.
  - `admittedAfter` admits the moved block with #8162's measure argument and
    certificate. Its acceptance is checked by evaluation (`rfl`) on the moved
    bodies, not transported by a theorem.
- **`after_checked`:** the preceding book, then the admitted block, is
  checked.
- **`after_equations` and `pair_equation_mem`:** the final world's block
  equations are #8162's equations, mapped. SIL-PAIR's definition is still one
  of its defining equations.
- **`after_models`:** take any model `N` of `prefixWorld` with a `CdrSize`.
  - The admitted model is a model of the final world.
  - Its reduct to `prefixWorld` is `N`, so SIL-PAIR keeps its interpretation,
    and SIL-PAIR's equation holds in the admitted model.
  - Its reduct to #8162's block signature is #8162's block model over `N`'s
    reduct.
- **`after_model`:** such a model exists for the whole development. It
  restricts to the initial object model, using `Book.expand` for the
  preceding book.
- **Collision tests:** two examples in `Tests.lean` refuse a collision rather
  than resolve it. Each isolates one requirement.
  - A preceding definition named SIL-EVENS breaks `MembersFreshIn`. That
    world names no theorems.
  - A preceding theorem named SIL-ODDS breaks `TheoremNamesFresh`. That
    world's signature is `prefixWorld`'s, where `membersFresh` still holds.

### Weakening, not calling earlier definitions

`after_body` states that the moved bodies are #8162's bodies with their old
terms mapped. They call no function that the preceding book added. Calling
an earlier definition is a separate ability, covered next.

## Calling an earlier definition (`Upstream/Calls.lean`)

### The typed old-call case

`Translated.Recursive.Profile` has a new flag, `calls`, which defaults to
`false`. With `calls`, `oldTermWith` turns a one- or two-argument call into
the old term `.app f args` when all of the following hold:
- **External callee:** the call is not a built-in primitive.
- **Unreserved name:** the name is not in `reservedNames`, at any arity. The
  reserved names are CONSP, CDR, CAR, EQ, ENDP, CONS, EQUAL and BINARY-+.
  CONSP, CDR, CAR, EQ and EQUAL dispatch as before. A reserved name at
  another arity is not an old call, even when both signatures declare it
  there; for example EQ with one argument, or CAR with two.
- **Old signature:** `oldCallWith` resolves the name in the profile's `old`
  signature at the call's arity.

Unknown names and wrong arities give `none`.

BINARY-+ keeps its own path. `lower` always makes it the built-in primitive,
which only the profile's `plus` lowers. Without `plus` it does not lower, and
a hand-built external callee named BINARY-+ is reserved.

`Laws` gains `old`, a law only when `calls` holds. Each old symbol the
source also declares is interpreted the same way by the source and the old
model. `oldCallWith_sound`, and through it `oldTermWith_sound` and
`lowerBodyWith_sound`, prove that such a call evaluates to the source's call.

Existing profiles are unchanged. `listProfile` and `arithProfile` set
`calls := false` and keep the same lowerings. The existing `Laws` instances
take the new field's default. SIL-COPY, SIL-COUNT, the mutual examples and
the ProofFormats TrueListp, BinaryAppend and AppendToNil modules all build
unchanged.

### SIL-PAIRS

The example definition is:

```lisp
(defun sil-pairs (x)
  (if (endp x) 'nil (cons (sil-pair (car x)) (sil-pairs (cdr x)))))
```

It is written as translated syntax: a toy, not an ACL2 export. It follows
#8187's `prefixBook`, which defines SIL-PAIR.

- **Lowering:** with `callProfile` (old signature `prefixWorld`'s, `calls`),
  `(sil-pair (car x))` lowers to the typed `.app` of SIL-PAIR. It sits in the
  CONS context beside the recursive call. Without `calls`, the same body does
  not lower (`pairs_needs_calls`).
- **Source equation** (`pairs_equation`): the checked body, under the source
  interpretation, is the admitted value. It comes from `lowerBodyWith_sound`
  with `pairsLaws`, whose `old` law ties SIL-PAIR to the preceding model's
  `(cons x x)`. `pairs_cons` shows the call is real: on `(a . d)` the value
  is `((a . a) . (sil-pairs d))`.
- **The law comes from the book** (`pair_from_book`): in any object model of
  `prefixWorld`, SIL-PAIR is `(cons x x)`, by `prefixBook`'s definition. The
  `old` law uses `pairInterp`, which is such a model (`prefix_models`).
- **Admission:** the existing CDR certificate `.ite (.apply [.base, .cdr 0])
  .base` is accepted by evaluation. The block is an `AdmittedBlock` over
  `prefixWorld`.
- **World:** `pairs_checked` shows the development (`prefixBook`, then the
  block) is checked. `pairs_preserves_pair` shows the admitted model:
  - restricts to the preceding model;
  - satisfies SIL-PAIR's equation;
  - interprets SIL-PAIR as `(cons x x)`;
  - interprets SIL-PAIRS as the admitted value.

### Tests and rejections

All of these are `rfl` examples in `Tests.lean`:
- **Unknown name:** a call to a name only the source declares gives `none`.
- **Wrong arity:** SIL-PAIR at arity two, against the old signature's arity
  one, gives `none`.
- **Reserved names at other arities:** EQ with one argument, CAR with two,
  and ENDP outside an IF test give `none`, though both signatures declare
  them there.
- **Primitive dispatch:** with CAR declared in the old signature, `(car x)`
  is still `.car`.
- **BINARY-+:** with `plus` it lowers to `plus`. Without `plus` it gives
  `none`. A hand-built external BINARY-+ callee gives `none`.
- **A binary old call:** `(sil-join x x)`, declared at arity two by both
  signatures, lowers to the typed `.app`. Through `oldTermWith_sound`, its
  value is `(cons x x)` under a two-argument model.

Old/member collisions are rejected at block construction, not by the
lowerer:
- **The lowerer:** it resolves member names first. With SIL-PAIR as a
  member, `(sil-pair (car x))` lowers to a member call (a `Tests.lean`
  example).
- **The block:** a lowered body becomes a block only if its members are
  undeclared in the old signature (`Block.fresh`). `no_pair_member` shows
  that no block over `prefixWorld` has SIL-PAIR as a member.

### Guards

`lowerBodyWith_guards` applies unchanged to the new profile
(`pairs_member_guards`). Its conclusion concerns member guards only: wherever
the checked obligation holds, SIL-PAIRS's own guard holds at its recursive
call.

#### Old calls

The lowered IR keeps each old call as a typed `Term.app f args`, and keeps
IF structure in `Term.ite` and `Body.ite`. So the same checked obligation
also guards the old calls a lowered body reaches. The reached calls are
defined by two predicates, which are not evaluators:
- **`oldCallsSatisfy`** marks the `.app` nodes a term reaches. IF branches
  count only under the test outcome that selects them.
- **`bodyOldCallsSatisfy`** covers a body's tests, base terms and member-call
  arguments on the taken branches.

`OldGuard G f args` is the source guard table's guard of the same name, at
the call's arguments.

`lowerBodyWith_oldGuards`
(`Proofs/Logic/ACL2/Translated/RecursiveLoweringOldGuards.lean`, with
term-level `oldTermWith_guards` and `oldArgsWith_guards`) states the bridge:
a successful lowering whose checked obligation holds satisfies `OldGuard`
at every such reached call.
- **What it uses:** the profile laws, `oldTermWith_sound` for test values and
  call arguments, and the obligation's own guard check at each external
  call.
- **No new machinery:** no new evaluator and no guard table in the world.

For SIL-PAIRS:
- **`pair_guard_reached`:** on `(a . d)`, the reached `(sil-pair (car x))`
  satisfies SIL-PAIR's source guard at `a`.
- **`strong_rejected`:** with SIL-PAIR's guard strengthened to `(consp x)`,
  the obligation is false at `(1)`. The obligation itself checks the
  helper's guard on the taken branch.
- **`untaken_branch`:** at NIL the obligation holds under the strengthened
  guard, though that guard fails at `(car nil)`. A branch-insensitive claim
  about every syntactic call would be false.

#### Boundaries

- **Contexts:** a context term of `Body.apply` is evaluated at the values of
  recursive results. Its old calls are excluded from `bodyOldCallsSatisfy`.
  Guarding them needs those values, that is the admitted recursion.
- **BINARY-+ under `plus`:** the theorem assumes `P.plus = none`. Under
  `plus`, BINARY-+ lowers to an old `.app`, but its guard is the primitive's
  (`G.primitive`), not an `OldGuard`. That case covers `arithProfile`'s
  context call too.
- **Models and worlds:** the guard is a fact about the source guard table
  and the source evaluation. Worlds still have no guard table.

### Still missing

- **Other arities:** old calls of arity zero or more than two. `oldTermWith`
  projects arguments only in its one- and two-argument cases.
- **Body arguments:** old calls whose arguments are recursive results (an old
  call as a context, as BINARY-+ is with `plus`). `(sil-pair (sil-pairs (cdr
  x)))` does not lower.
- **Certificate transport:** a theorem that `Certificate.check` is unchanged
  by `Body.mapOld`, so that an `AdmittedBlock` moves without re-checking.
- **Guards:** worlds have no guard table, and the CDR size is still required.
- **Block events in books:** making a block an entry of `Book` would change
  `Event`. `Book.valid`, `expand` and `entails_iff` would then need
  termination evidence for every model. That is a redesign, not an adapter.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_recursion_mutual.py "$work/acl2" "$work/recursion-mutual.json"
cmp "$work/recursion-mutual.json" corpus/acl2/recursion-mutual-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_recursion_mutual.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Tests
```
