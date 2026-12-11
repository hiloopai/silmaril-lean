# TLA+ Sequences profile

The mathematical interpretation uses the graph convention in *Specifying
Systems* §18.1. A sequence is a function whose domain is exactly `1..n` for
some natural number `n`. `Graph.tuple_of_domain` proves that every such graph
has a tuple representation. `Value.tuple_injective` gives uniqueness.
`SetData.sequences S` is the union over natural lengths of the function
sets `[1..n -> S]`. Its membership laws give both that union equation and
the equivalent condition that every element of a tuple belongs to `S`.
The length zero graph is included even for an empty alphabet.
[Reference §18.1](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=357) ·
[Mathematical definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Sequences/Defs.lean) ·
[Checked laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Sequences/Thms.lean)

| Operator | Admissible inputs and result |
| --- | --- |
| `Seq(S)` | A recognized tagged set. Returns the tagged set of all finite sequences over it. |
| `Len(s)` | A recognized sequence graph. Returns its natural length as a tagged integer. |
| `Append(s, e)` | A recognized sequence graph and any tagged element. Places the element at the new last position. |
| `Head(s)` | A recognized graph with key `1`. Uses the reference application `s[1]` and returns that value. |
| `Tail(s)` | A recognized nonempty sequence graph. Removes the first element and reindexes from `1`. |

For other operands the corresponding operation returns the fixed
`SequencePolicy` value for the operation and its original operands. This
includes `Head(<<>>)` and `Tail(<<>>)`. `Len`, `Append`, and `Tail` recognize
exactly the sequence domains above. The interpretation is mathematical and
noncomputable. [Tagged operator definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Sequences/Defs.lean)

## SelectSeq

The pinned body defines `F[0]` as the empty sequence and extends `F[i-1]`
with `s[i]` precisely when `Test(s[i])` is true. `selectSeqPrefix` models
this recurrence over the ordered tuple payload. `selectSeqPrefix_snoc`
gives the append-or-retain step, and `selectSeqPrefix_eq_filter` proves
that the result keeps exactly the matching entries in input order, with
multiplicity. `Value.selectSeq_reference` lifts the equation to tagged
graphs when the input is a sequence and the test agrees with a Boolean
predicate on its entries. The value interpretation returns `none` for a
non-sequence operand or any non-Boolean test result on its entries.
[Pinned SelectSeq](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Sequences.tla#L53-L65) ·
[Tagged equations](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Sequences/Thms.lean)

`DataElab.Sequences.SelectSeq.check` resolves and level-checks the caller
and its imports against the original parsed Naturals and Sequences files.
The caller verifies those files against the hashes below before supplying
them at the reserved IDs. The adapter selects a nullary constant- or
state-level definition whose result is a direct call to the resolved
Sequences declaration at unit 8. Ordinary enclosing `LET` definitions
are supported. The actual may be a unary `LAMBDA` or a bare unary named
operator whose application expands in the collection fragment. The
operator application uses a fresh element slot and retains the resolver's
binding identities and lexical context. `CheckedCall.eval_eq_reference`
connects this checked call to the tagged recurrence under the sequence
and Boolean premises. This boundary covers unqualified calls and actuals.
General nested `SelectSeq` expressions, qualified calls and actuals,
signature-only operators, and arbitrary recursive expansion are outside
this profile.
[Checked adapter](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/SelectSeq/Defs.lean) ·
[Native parsed fixtures and axiom audit](../../../tests/semantics/tla-sequence-source/SelectSeq.lean)

### Naturals tool stubs in the direct adapter

The pinned Naturals file is a set of tool stubs: `a > b == a = b`,
`a + b == {a, b}`, `Nat == { }`. The direct adapter's signature is empty, so it
cannot interpret them. Before this change it expanded their bodies, so
`SelectSeq(<<10, 25, 30>>, LAMBDA e : e > 25)` lowered its actual to `e = 25`
and had value `<<25>>`. TLC gives `<<30>>`.

`check` now lowers through the shared call core with the primitive test
`Slices.naturalsStub`: every declaration at the reserved Naturals ID stays a
primitive application. With no signature entry, the first one reached fails
with `Diagnostic.toolStub` at its pinned ID. This holds in the operand and the
actual, whether the stub is reached directly, through a caller operator such as
`Big(e) == e > 25`, or through an expanded Sequences body. `Tail`'s bound
reaches `Nat` through `Len`, and `Append` reaches the stubs through `\o`. An
unnamed `INSTANCE Naturals` resolves to the same IDs and is rejected the same
way. A qualified `N!>` stays an unsupported qualified reference, as before.

The test is by binding identity, not by spelling. The resolver rejects a
caller module under the reserved ID, and the caller attests that the module at
that ID is the pinned file. So a caller's own `a > b == a = b`, in a module that
does not extend Naturals, or a decoy module named `Naturals` under another ID,
is a caller definition and still expands from its body.

Compatibility: a call whose operand and actual reach no Naturals declaration
lowers to the same terms as before. Examples are equality tests over literals,
caller variables and captured LET definitions, and the pinned `Head`, whose
body is `s[1]`. The four native fixtures and their equations are unchanged.
Calls that reached a stub were accepted before with stub semantics and are now
rejected. Migrate them to `checkMixed`, which interprets the admitted stubs
(`Nat`, `+`, `-`, `<`, `>`, `\leq`, `..`) as Naturals primitives and rejects the
others, such as `*`, at their pinned IDs.

| Definition in `SelectSeqStubs` | Pinned TLC | `check` | `checkMixed` |
| --- | --- | --- | --- |
| `Equal == SelectSeq(<<10, 25, 30, 25>>, LAMBDA e : e = 25)` | `<<25, 25>>` | accepted, `e = 25` | accepted |
| `Headed == SelectSeq(<<10, 25>>, LAMBDA e : e = Head(<<25>>))` | `<<25>>` | accepted | accepted |
| `Direct == SelectSeq(<<10, 25, 30>>, LAMBDA e : e > 25)` | `<<30>>`, not `<<25>>` | `toolStub` at `>` (unit 6) | `<<30>>`, proved |
| `Named == SelectSeq(<<10, 25, 30>>, Big)` with `Big(e) == e > 25` | `<<30>>` | `toolStub` at `>` | accepted |
| `Sum == SelectSeq(<<10 + 15, 30>>, LAMBDA e : e = 25)` | `<<25>>` | `toolStub` at `+` (unit 1) | accepted |
| `Through == SelectSeq(Tail(<<10, 25>>), LAMBDA e : e = 25)` | `<<25>>` | `toolStub` at `Nat` (unit 0) | accepted |
| `Product == SelectSeq(<<10, 25>>, LAMBDA e : e * 1 = 25)` | `<<25>>` | `toolStub` at `*` (unit 3) | rejected at `*` |
| `Own` in `SelectSeqOwnGt`, with its own `a > b == a = b` | `<<25>>` | accepted, `e = 25` | — |

The Lean module proves `Direct`'s mixed value `<<30>>` and that it differs from
the stub reading `<<25>>`, and it audits the transitive axioms of `check` and
both results. The reference script has SANY accept both fixtures and reject
redeclaring `>` while extending Naturals, and has TLC check every value in the
table, including `Direct # <<25>>`.
[Stub fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures/SelectSeqStubs.tla) ·
[Caller `>` fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures/SelectSeqOwnGt.tla) ·
[Lean controls](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/SelectSeqTests.lean) ·
[Pins and oracle](../../../scripts/tla-sequence-slices/check.py) ·
[Pinned Naturals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla)

## Concatenation and SubSeq

The pinned bodies are:

```tla
Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n
s \o t == [i \in 1..(Len(s) + Len(t)) |-> IF i \leq Len(s) THEN s[i]
                                                           ELSE t[i-Len(s)]]
SubSeq(s, m, n) == [i \in 1..(1+n-m) |-> s[i+m-1]]
```

TLA+ gives infix `-` a higher precedence than `+`, so the parsed `SubSeq`
bound is `1 + (n - m)` and the index is `i + (m - 1)`. *Specifying Systems*
§18.1 describes `SubSeq(s, m, n)` as `<<s[m], ..., s[n]>>`.
[Reference §18.1](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=357) ·
[Pinned bodies](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Sequences.tla#L25-L51)

### Mathematical equations

`Value.lenChoice`, `Value.concatBody` and `Value.subSeq` transcribe the three
bodies on tagged values. They take the fixed numeric policy and, for `Len`,
the model's choice.

| Law | Statement |
| --- | --- |
| `lenChoice_tuple` | On a tuple, the `Len` choice is the tuple length for every choice policy. |
| `lenChoice_of_no_length` | When no `1..n` equals `DOMAIN s`, `Len(s)` is the shared no-witness choice. |
| `concatBody_tuple` | At the two tuple lengths, the `\o` body is the tuple of `xs ++ ys`. |
| `subSeq_of_lt` | `SubSeq(s, m, n) = << >>` for every `s` whenever `n < m`, including `n = m - 1`. |
| `subSeq_tuple` | For `1 ≤ m ≤ n + 1 ≤ Len(s) + 1`, the result is the list slice `(xs.drop (m - 1)).take (n + 1 - m)`. |
| `subSeq_prefix`, `subSeq_suffix`, `subSeq_whole` | `SubSeq(s, 1, k)`, `SubSeq(s, k + 1, Len(s))` and `SubSeq(s, 1, Len(s)) = s` for `0 ≤ k ≤ Len(s)`. |
| `concatBody_subSeq_adjacent` | Adjacent slices at any split point concatenate back to `s`. |
| `apply_subSeq`, `apply_subSeq_outside` | Position `i` of the result is `s[i + m - 1]`. At a source index outside `1..Len(s)` that is the fixed application policy. |

[Definitions](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Sequences/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Sequences/Thms.lean)

### Source profile

`Sequences.Slices.resolve` takes the parsed pinned `Naturals` and `Sequences`
trees under their reserved module identities. `Checked.lowerState` uses the
ordinary level-checked collection lowering. `Len` (unit 2), `\o` (unit 3) and
`SubSeq` (unit 7) expand from their own parsed bodies. No Sequences
declaration has a direct interpretation: `Slices.signature` contains only the
pinned Naturals stubs at their parsed IDs. `Seq`, `Append`, `Head`, `Tail` and
`SelectSeq` are withheld in this default `slices` profile and fail at their
pinned IDs, as do unadmitted Naturals stubs such as `*`. The opt-in
[mixed profile](#mixed-profile-append-head-and-tail) also admits `Append`,
`Head` and `Tail`. The signature-only BoundedQueue profile and the direct
`SelectSeq` adapter are unchanged.
[Source selector](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Defs.lean)

`concatTerm`, `subSeqTerm` and `lenTerm` name the expanded bodies with a
separate term for each copy of an actual. `eval_concatTerm` and
`eval_subSeqTerm` evaluate them whenever each copy denotes the same value
under every witness assignment, so they compose over nested expansions.
`eval_subSeqTerm` holds for any first operand and integer bounds.
[Source equations](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Thms.lean)

### Fixture and checks

The fixture defines `S == <<10, 20, 30>>` and `T == <<40, 50>>`. The Lean test
module checks the pinned declaration IDs and arities and the `LOCAL INSTANCE`
visibility. It quotes the lowered terms and proves their values over
arbitrary tagged policies and valuations.

- `S \o T = <<10, 20, 30, 40, 50>>`, `<< >> \o T = T`, `S \o << >> = S` and
  `(S \o T) \o <<60>> = S \o (T \o <<60>>)`.
- `SubSeq(S, 2, 3) = <<20, 30>>`, `SubSeq(S, 1, 3) = S` and `SubSeq(S, 2, 2) = <<20>>`.
- `SubSeq(S, 1, 0)`, `SubSeq(S, 4, 3)` and `SubSeq(S, 3, 1)` are `<< >>`.
- `SubSeq(S, 1, 1) \o SubSeq(S, 2, 3) = S` and `SubSeq(S \o T, 3, 4) = <<30, 40>>`.
- `SubSeq(x, 1, 1) \o SubSeq(x, 2, Len(x)) = x` for the state variable `x`
  in every state where `x` is a nonempty sequence.
- A module that redeclares `SubSeq` at top level, or `\o` in a `LET`, while
  extending Sequences fails resolution with a conflict at the pinned origin.
  A module named `Sequences` under another identity keeps its own `\o` and
  `SubSeq` bodies. A caller entry cannot replace the reserved module.

The test module audits the transitive axioms of these results and of the
public laws: only `propext`, `Classical.choice` and `Quot.sound` appear.

```sh
python3 -I scripts/tla-sequence-slices/check.py
python3 -I scripts/tla-sequence-slices/check.py --reference
```

The script verifies the standards' SHA-256 pins and builds the test module
with `--wfail`. The optional Java check builds SANY and TLC from the pinned
archive. SANY accepts both standards and the fixture and rejects the two
redeclarations ("already defined or declared"). TLC, which overrides `\o`,
`SubSeq` and `Len` in `tlc2.module.Sequences`, checks the 12 constant
equations above and the state split from `x = <<1, 2>>`.
[Source fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures/SlicesSource.tla) ·
[Lean equations and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Tests.lean) ·
[Pins and oracle](../../../scripts/tla-sequence-slices/check.py) ·
[Pinned TLC overrides](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/Sequences.java#L147-L326)

### Reference, TLC and fixed policies

| Case | Reference body | Lean source path | Pinned TLC |
| --- | --- | --- | --- |
| `n < m`, any `s`, e.g. `SubSeq(TRUE, 2, 1)` | `<< >>`: the domain `1..(1+n-m)` is empty and `s` is never applied. | `<< >>` (`subSeq_of_lt`) | `<< >>` when `s` is a sequence. Error for `TRUE`: the first argument of SubSeq should be a sequence. |
| `m < 1` with `m ≤ n`, e.g. `SubSeq(S, 0, 1)` | Length `n - m + 1`. `s[0]` is unspecified. | Length 2. Position 1 is `numeric .apply [S, 0]` and position 2 is `10`. | Error: the second argument must be in the domain of the first. |
| `n > Len(s)` with `m ≤ n`, e.g. `SubSeq(S, 3, 4)` | Length 2. `s[4]` is unspecified. | Position 1 is `30` and position 2 is `numeric .apply [S, 4]`. | Error: the third argument must be in the domain of the first. |
| Non-sequence operand of `\o`, e.g. `S \o TRUE` | `Len(TRUE)` is an unspecified choice, so the result is unspecified. | Goes through the body's own `DOMAIN`, choice, `+`, `..` and constructor policies. With policies whose results are not integers or sets, it is `collection (.function (numeric .interval [1, numeric .add [3, noWitness]]))`. | Error: `t \o s` when s is not a sequence. |
| Non-integer `m` or `n` | Unspecified arithmetic. | The fixed numeric policy, through `eval_subSeqTerm`'s integer premises. Not separately tested. | Error per the pinned override: the argument should be a natural number. Not tested. |
| Strings | `"ab" \o "c"` is a character sequence. | Not in this profile. The opt-in [`StringSequences` profile](tla-strings.md#sequence-operators-on-strings) adds `STRING` to it and proves `Len`, `\o` and `SubSeq` on string literals. | TLC concatenates and slices its string values. It rejects mixed string and tuple operands, and its `Len` counts UTF-16 code units. [Compared](tla-strings.md#sequence-operators-on-strings) |

The out-of-domain results are statements about the fixed tagged policies,
not about any particular value the reference assigns. The TLC rejections are
tool behavior, not reference semantics. In particular `SubSeq(TRUE, 2, 1)` is
`<< >>` in the reference body.

### Qualified calls

The same profile lowers qualified calls through a nullary named instance
`Q == INSTANCE Sequences`, which may be LOCAL. The resolver gives each
Sequences export a member ID owned by the caller's INSTANCE unit, with its
pinned declaration as home. The LOCAL INSTANCE of Naturals inside Sequences
contributes no member, so `Q!Nat` is an unknown name. A named instance
binds no unqualified names: with only `Q`, a bare `SubSeq` is unknown, and a
caller may declare its own `SubSeq` next to `Q!SubSeq`.

`Checked.lowerState` passes qualified calls to the checked INSTANCE replay
that the instance lowering already uses. Replay looks up the resolved member,
prepares its substitutions in the caller's frame and calls the home binding
with the caller's actuals. Sequences declares no constants or variables, so
there are none to substitute here. The home then takes the unqualified path.
`Len`, `\o` and `SubSeq` expand from their pinned bodies, and every other
member fails at its pinned ID. Each actual is lowered in the caller's scope
before the body is expanded. A caller name spelled like a formal or the body
binder `i` therefore keeps its own binding. Calls are matched by resolved
binding IDs and never by spelling.

Pinned SANY accepts `Q!\o(s, t)` and rejects the infix form `s Q!\o t` with a
parse error. The native parser rejects the infix form too. Qualified
concatenation is the prefix call.
[Pinned grammar](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/javacc/tla%2B.jj)

The [qualified fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures/QualifiedSource.tla)
extends only Naturals and defines `S` and `T` as in the unqualified fixture.
The test module checks the following.

- The plan targets the reserved Sequences identity and has no parameters or
  substitutions. It has eight caller-owned members whose homes are units 1–8.
- `Q!SubSeq(S, 2, 3)`, `Q!\o(S, T)`, `Q!SubSeq(Q!\o(S, T), 3, 4)` and
  `Q!SubSeq(TRUE, 2, 1)` lower to the same terms as the unqualified
  `SubSeq(S, 2, 3)`, `S \o T`, `SubSeq(S \o T, 3, 4)` and `SubSeq(TRUE, 2, 1)`.
  `qualified_eq_unqualified` proves this by `rfl`, so the values follow from
  the unqualified equations.
- `Q!SubSeq(<<s, i, m>>, m, n) = <<i, m>>` holds, where the caller defines
  `s`, `m`, `n` and `i`.
- `Q!\o(Q!SubSeq(x, 1, 1), Q!SubSeq(x, 2, Q!Len(x))) = x` holds in every
  state where `x` is a nonempty sequence.
- `Q!Seq`, `Q!Append`, `Q!Head` and `Q!Tail` fail at their pinned IDs.
  `Q!SelectSeq` fails with an unsupported primitive signature, and `*` in an
  actual fails at its Naturals ID.
- `Q!Nat` and `Q!Foo` are unknown names. `Q!SubSeq(<<1>>, 1)` is an arity
  mismatch, and a bare `SubSeq` is unknown.
- A caller's own `SubSeq` expands its own body and `Q!SubSeq` the pinned one.
  A LOCAL `Q` lowers in its host, and a module that extends the host cannot
  name `Q!SubSeq`.
- A named instance of a module called `Sequences` under another identity
  expands that module's bodies (`5` and `7`).

The axiom audit covers these theorems. The reference check has pinned SANY
accept the fixture, the LOCAL host and the caller's own `SubSeq`. SANY rejects
`Q!Nat`, `Q!Foo`, the arity mismatch, the bare `SubSeq`, the infix form and
the extender, as above. TLC checks `Middle`, `Joined`, `Spanning`, `Shadowed`
and `StateSplit` from `x = <<1, 2>>`.

The equivalence is proved for each fixture by `rfl` on the lowered terms.
There is no general theorem about the lowering function yet. Parameterized
instances `Q(a) == INSTANCE Sequences`, instances inside `LET`, nested
qualification and qualified operator arguments are not part of this profile.

### Mixed profile: Append, Head and Tail

`Checked.lowerState` takes a `Profile`. The default `slices` profile is the
one above. `mixed` also expands `Append` (unit 4), `Head` (unit 5) and `Tail`
(unit 6) from their pinned bodies, with the same lowering, resolved-ID
admission and checked INSTANCE replay:

```tla
Append(s, e) == s \o <<e>>
Head(s) == s[1]
Tail(s) == CASE s # << >> -> [i \in 1..(Len(s)-1) |-> s[i+1]]
```

`Seq` and `SelectSeq` stay withheld at their pinned IDs in both profiles, and
so do the unadmitted Naturals stubs. The pinned bodies fix the fallbacks.
`Head(s)` is the reference application `s[1]`, so `Head(<< >>)` takes the
fixed application policy. `Tail`'s CASE has no OTHER, so `Tail(<< >>)` takes
the model's no-witness choice. Any other operand takes the arm. Pinned TLC
rejects both empty cases with "Attempted to apply Head (Tail) to the empty
sequence". As in the out-of-domain table above, the Lean values are
statements about the fixed policies, not values the reference assigns.
[Pinned bodies](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Sequences.tla#L36-L46)

`appendTerm`, `headTerm`, `tailArmTerm` and `tailTerm` name the expanded
bodies, again with a separate term for each copy of an actual. `Append`
reuses `concatTerm` with `<<e>>` as its second operand and keeps the `\o`
constructor site.

| Law | Statement |
| --- | --- |
| `tailBody_eq_subSeq` | The `Tail` arm at an integer length `n` is `SubSeq(s, 2, n)`, for every `s`. |
| `tailBody_cons` | On a nonempty tuple `x :: xs` at its length, the arm is the tuple of `xs`. |
| `denotes_appendTerm_tuple` | On a tuple operand, the expanded `Append(s, e)` is the tuple with `e`'s value appended. |
| `eval_headTerm`, `denotes_headTerm_cons`, `denotes_headTerm_empty` | `Head(s)` is `s[1]` for every operand: the first element of a nonempty tuple, and the fixed application policy at `<< >>`. |
| `eval_tailTerm`, `eval_tailArmTerm`, `denotes_tailTerm_cons`, `denotes_tailTerm_empty` | `Tail(s)` is the no-witness choice at `<< >>` and the arm otherwise. At an integer `Len` choice the arm is `tailBody`. A nonempty tuple loses its first element. |

[Tagged laws](../../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Sequences/Thms.lean) ·
[Source equations](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Thms.lean)

The [mixed fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures/MixedSource.tla)
extends Naturals and Sequences, declares `Q == INSTANCE Sequences`, and
reuses `S` and `T`. The test module proves the following over arbitrary
tagged policies and valuations.

- `Append(S, 40) = <<10, 20, 30, 40>>`, `Head(SubSeq(S \o T, 2, 4)) = 20`,
  `Tail(SubSeq(S \o T, 2, 4)) = <<30, 40>>`,
  `SubSeq(Append(S \o T, 60), 5, 6) = <<50, 60>>` and
  `<<Head(S)>> \o Tail(S) = S`.
- `Q!Head(Q!SubSeq(Q!\o(S, T), 2, 4))` and `Q!Tail(...)` lower by `rfl` to the
  same terms as the unqualified calls.
- For state variables `x` and `y`: `SubSeq(Append(x, y), 1, Len(x)) = x` and
  `Head(SubSeq(Append(x, y), Len(x) + 1, Len(x) + 1)) = y` whenever `x` is a
  sequence, for any `y`. `<<Head(x)>> \o Tail(x) = x` and
  `Tail(Append(x, Head(x))) = SubSeq(x, 2, Len(x)) \o <<Head(x)>>` whenever
  `x` is a nonempty sequence.
- `Head(SubSeq(S, 2, 1))` is the application policy at `<< >>` and key `1`,
  and `Tail(SubSeq(S, 2, 1))` is the no-witness choice.
- The `slices` profile still rejects `Append`, `Head` and `Tail` in this
  fixture at their pinned IDs. The mixed profile rejects `Seq`, `SelectSeq` and
  `*` at theirs.
- A caller's own `Head` beside `Q!Head` expands its own body, and redeclaring
  `Head`, or `Append` in a `LET`, while extending Sequences conflicts at the
  pinned origin. A module named `Sequences` under another identity keeps its
  own `Append`, `Head` and qualified `Tail` (`5`, `6` and `7`).

The axiom audit covers these results and laws: only `propext`,
`Classical.choice` and `Quot.sound` appear. The reference check has pinned
SANY accept the fixture and the caller-owned `Head`, and reject the two
redeclarations. TLC checks the 11 equations above, including the qualified
ones, from `x = <<1, 2>>, y = 3` while `Next` appends `y` up to length 4, and
rejects both empty-operand definitions.

The compositions are proved per fixture. There is no general theorem about
the lowering function. `SelectSeq` stays withheld inside lowered expressions:
its pinned body is a recursive function definition. A checked endpoint call
composes it with this profile, as described in the next section. Strings
in this profile, richer INSTANCE forms and closed-form `Append` values on non-sequence
operands are not covered.
[Lean equations and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/MixedTests.lean) ·
[Pins and oracle](../../../scripts/tla-sequence-slices/check.py)

### Mixed SelectSeq calls

`SelectSeq.checkMixed` takes a registry from `Slices.resolve` and a root
definition. It makes the same checks as the direct adapter: the result,
under ordinary `LET` definitions, is an unqualified call resolved to the pinned
declaration at unit 8. The actual is a unary `LAMBDA` or a bare operator name.
The definition is closed and at most state level. The operand and actual are
then lowered with `Slices.signature` and `Profile.mixed.keepsPrimitive`, the
signature and resolver that `Checked.lowerState` uses in the mixed profile.
Lowering goes through checked INSTANCE replay, so `Len`, `\o`, `Append`,
`Head`, `Tail` and `SubSeq` expand from their pinned bodies, including
qualified calls. The Naturals stubs stay primitives at their parsed IDs.
`Seq`, a nested `SelectSeq` and unadmitted stubs such as `*` fail at their
pinned IDs. The value is `Value.selectSeq` of the operand and the actual
applied to a fresh element slot, as in `CheckedCall.eval`. Both `lowerState`
profiles are unchanged. Their primitive test now calls the shared
`Slices.naturalsStub` for its Naturals part. The direct adapter rejects the
stubs instead of expanding them; see
[Naturals tool stubs](#naturals-tool-stubs-in-the-direct-adapter).
[Checked call](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/SelectSeq/Defs.lean)

| Law | Statement |
| --- | --- |
| `MixedCall.eval_eq_reference` | On a sequence operand whose actual agrees with a Boolean test on its entries, the call is the pinned recurrence `selectSeqPrefix`. |
| `MixedCall.eval_of_denotes` | The same, with the operand given by `Slices.Denotes`, so the `\o`, `SubSeq`, `Append`, `Head` and `Tail` equations supply it. The result keeps the passing entries in order. |
| `MixedCall.eval_of_nonsequence`, `MixedCall.eval_of_nonboolean` | An operand that is not a sequence, or a non-Boolean test result at any entry, gives `none`. |

[Laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/SelectSeq/Thms.lean)

The [SelectSeq fixture](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures/SelectSeqSource.tla)
extends Naturals and Sequences, declares `Q == INSTANCE Sequences`, and
reuses `S` and `T`. The test module checks the calls from the parsed fixture
and proves the following over arbitrary tagged policies and valuations.

- `SelectSeq(SubSeq(S \o T, 2, 4), LAMBDA e : e > 25) = <<30, 40>>`,
  `SelectSeq(Append(S, 40), Big) = <<30, 40>>` with `Big(e) == e > 25`, and
  `LET Bound == Head(S) IN SelectSeq(Tail(S \o T), LAMBDA e : Bound + 15 < e) = <<30, 40, 50>>`.
  The predicates call the Naturals `>`, `<` and `+` primitives.
- `SelectSeq(Q!SubSeq(Q!\o(S, T), 2, 4), LAMBDA e : e > 25)` lowers by `rfl`
  to the same operand, element slot and predicate as the unqualified call.
- For state variables `x` and `y`: `SelectSeq(Append(x, y), LAMBDA e : e # y)`
  keeps the entries of `x` other than `y` whenever `x` is a sequence.
  `SelectSeq(SubSeq(x, 2, Len(x)), LAMBDA e : e # Head(x))` keeps the entries
  after the first that differ from it whenever `x` is a nonempty sequence.
- With `x = << >>` the same `Window` call is `<< >>`, as is
  `SelectSeq(SubSeq(<< >>, 2, Len(<< >>)), LAMBDA e : e # Head(<< >>))`. The
  predicate's `Head(<< >>)` is outside `Head`'s domain but is never applied.
- `SelectSeq(Head(S), LAMBDA e : TRUE)` has the non-sequence operand `10`, and
  `SelectSeq(S, LAMBDA e : e + 1)` has a non-Boolean test. Both are `none`.
- Both `lowerState` profiles still reject the fixture's `SelectSeq` at its
  pinned ID. On the same call, the direct adapter lowers `e > 25` from the
  stub to `e = 25`, while the mixed call keeps the Naturals `>`.
- A module named `Sequences` under another identity, or a root declaration
  named `SelectSeq`, reports a wrong origin. A nested `SelectSeq`, `Seq` in
  the operand and `*` in the predicate fail at their pinned IDs. A decimal
  literal in the predicate is unsupported, and a primed predicate is not
  closed state level. `Tail(SelectSeq(...))` is not an endpoint call. An
  expression in the operator slot, a binary actual and a one-argument call fail
  resolution.

The axiom audit covers these results and laws: only `propext`,
`Classical.choice` and `Quot.sound` appear. The reference check has pinned
SANY accept the fixture and reject the three malformed calls. TLC checks the
constant values above, `QualifiedSelect = SliceSelect`,
`Dropped = SelectSeq(x, LAMBDA e : e # y)` and
`Window = SelectSeq(Tail(x), LAMBDA e : e # Head(x))` from `x = <<1, 2>>, y = 1`
while `Next` appends `y` up to length 4. TLC rejects the non-sequence and
non-Boolean calls.

The claim is limited to a checked endpoint call: a closed, at most
state-level definition whose result is one `SelectSeq` call. `SelectSeq`
under another operator, nested or qualified `SelectSeq` calls, lowering of
the recursive body, and general recursive-function or higher-order lowering
are not covered.
[Lean equations, controls and audit](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/SelectSeqTests.lean) ·
[Pins and oracle](../../../scripts/tla-sequence-slices/check.py)

## Library identity and source check

The adapter uses separate revision-qualified identities for `Sequences` and
`Naturals` at TLA+ revision `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c`.
It gives the resolver signature-only modules, admits the five sequence
operators plus `Nat`, `<`, `\leq`, `..`, `-`, `>` and `+` from Naturals, and maps the resolved
declaration IDs to their tagged interpretations. Each expression argument
contributes to its result level, up to action level. The client supplies the
link from source import names to these identities. The fixture verifies the
standard files' exact hashes, parsed declarations and arities, and
Sequences' `LOCAL INSTANCE Naturals`, which introduces no exports. The
standard definitions supply reference equations for the interpretation.
[Pinned Sequences](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Sequences.tla) ·
[Pinned Naturals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla) ·
[Adapter](../../../Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Defs.lean)

### Original Tail body

The six-module WriteThroughCache gate lowers the original `MemQWr` and
checks that `memQ' = Tail(memQ)` expands to a CASE in the original Sequences
module. For the value equation, a separate action calls the unchanged Tail
and Len definitions with the existing interpreted Naturals signature. This
fixture projects the Sequences import from `LOCAL INSTANCE Naturals` to
`EXTENDS Naturals` to link that signature. The pinned Naturals file supplies
tool stubs.

The value equation agrees with the checked Tail operator on all nonempty
sequence graphs. The empty tuple makes the original guard false, so the
source returns the model's empty-choice value. Any nonsequence passes the
inequality guard and goes through the ordinary domain, Len, arithmetic,
function and indexing operations with their respective policies. The
checked Tail operator uses `SequencePolicy .tail` for both the empty tuple
and nonsequences.
[Pinned Tail](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Sequences.tla#L41-L46) ·
[Pinned MemQWr](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L63-L67) ·
[Lean gate and equations](../../../tests/semantics/tla-sequence-source/Case.lean)

### BoundedQueue

The gate parses the complete pinned BoundedQueue fixture. For resolution and
level checking it projects exactly two units, retaining their zero-based
positions and expression trees. Unit 2, the anonymous
`ASSUME Capacity \in Nat`, becomes an anonymous proof-free statement. Unit 9, the named theorem
`QueueSafety`, becomes an anonymous proof-free statement with the original
`Spec => []TypeOK` body. The projection checks the assumption shape and the
theorem name, expression form and presence of a proof. All constants,
variables and definitions keep their source units. The statement selector
reads the two projected expressions back from the checked registry.

Lean proves that the denoted source assumption holds exactly when Capacity
is a tagged natural. The model also interprets Messages as a tagged set,
which is the domain of the standard `Seq` equation. This interpretation
premise is separate from the source module's sole Capacity assumption. The result allows every fixed malformed-operand policy in this
profile over those rigid values and arbitrary behaviors of the tagged state
space.

The collection equations give the empty initial tuple, the member-and-length
invariant, and the guarded append and dequeue steps. The temporal lowering
yields `Init /\ [][Next]_q /\ WF_q(Dequeue)`. Lean checks both observations
against the resolved `q` coordinate and checks the theorem's implication and
always modality. Induction uses the source square action, so an idle step
needs equality of `q` alone. Weak fairness is interpreted as part of the
source specification and the invariant proof needs only the initial and
step conjuncts. Lean proves satisfaction of the denoted theorem under the
premises above. That proof is written in Lean over the denotation; the
source proof tree is checked separately in
[the QueueSafety proof tree](#queuesafety-proof-tree). Queue liveness
theorems are outside the check. The sequence signature
admits `Head`, which the queue does not call. Concatenation, `SubSeq` and
recursion remain outside this signature profile; the first two have the
[parsed-body profile](#concatenation-and-subseq).
[BoundedQueue source](../../../tests/semantics/tla-parser/BoundedQueue.tla) ·
[Lean fixture](../../../tests/semantics/tla-sequence-source/BoundedQueue.lean) ·
[Temporal bridge](tla-data-temporal.md)

| Input | SHA-256 |
| --- | --- |
| BoundedQueue | `a92c8cfcb94e6a88b96d2d260def76c66bdffb45472c5df1a50c6223640ecccf` |
| Naturals | `73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84` |
| Sequences | `f613cffe14133769f0972b6f6e0139aaf0773004a51bac88ada382426e3eb7f4` |

```sh
python3 -I tests/semantics/tla-sequence-source/check.py
```

The gate builds with warnings as errors and audits the SelectSeq, sequence
and queue theorems for dependencies on axioms beyond the three allowed by
project policy.
It runs in `make check` with the library, sequence profile or DataElab
temporal targets.
[Gate](../../../tests/semantics/tla-sequence-source/check.py) · [Axiom policy](../../../policy.toml)

### QueueSafety proof tree

The same Lean fixture reads the original proof of `QueueSafety` with the
opt-in [temporal invariant profile](tla-proof-front-end.md#temporal-invariant-certificates).
The pinned tree is unchanged:

```
<1>1. Init => TypeOK                     OBVIOUS
<1>2. TypeOK /\ [Next]_q => TypeOK'       PROOF OMITTED
<1>3. QED BY <1>1, <1>2 DEF Spec
```

**Executable layer.** `TemporalInvariant.extract` finds `Spec` at unit 8,
whose conjuncts are `Init`, `[][Next]_q` and one fairness conjunct. It checks
that `<1>1` is `Init => TypeOK` and that `<1>2` is `TypeOK /\ [Next]_q => TypeOK'`
with `Next` and subscript `q`, and that QED cites both steps and `DEF Spec`.
It records the leaves `<1>1 OBVIOUS` and `<1>2 OMITTED`, so `<1>2` is
unresolved. `Plan.project` keeps units 0–9, removes the proof from unit 9 and
appends the two assertions as units 10 and 11. The resolver binds `Init`,
`Next`, `TypeOK`, `Spec` and `q` there to the same declarations as in the
statement. `lowerStatement` lowers unit 9 and `<1>1`, and the new
`lowerActionStatement` lowers the action-level `<1>2`. The parts the steps
share with the statement are compared after lowering and quoting.

**Kernel layer.** The quoted statement and steps form a
`TemporalInvariant.Decomposition`. Its equalities hold by `rfl`: `<1>1` is
`init ⇒ invariant` and `<1>2` is
`invariant ∧ [next]_observation ⇒ primed`, with the same predicates as in
`Spec => []TypeOK`. The lowered statement is the `lowered.safety` denoted by
the manual proof above (`original_statement`).

- **Intact tree.** Its leaves are `[("1", OBVIOUS), ("2", OMITTED)]`, so it
  has no `Certificate` (`original_not_admitted`).
  `original_of_preservation` states what remains: the statement follows by
  the generic rule from the `<1>2` obligation over the lowered predicates.
  The `<1>1` evidence and the `TypeOK'` transport are supplied.
- **Proof-complete variant.** The only change is the `<1>2` leaf, edited in
  memory to `BY DEF TypeOK, Next, Enqueue, Dequeue`. Its `Certificate` has
  `admitted := rfl`, and `certifiedQueueSafety` proves the same lowered
  statement by `Certificate.sound` under the hypotheses of `queueSafety`.
  - The `OBVIOUS` leaf's evidence reuses `init_establishes` and
    `invariant_typeOK`.
  - The `BY` leaf's evidence reuses `next_preserves`, plus the new
    `typeOK_tuple`: a queue satisfying `TypeOK` is a tuple. `TypeOK'` is
    `TypeOK` at the successor by `Iff.rfl`.
  - The gate follows this file's declarations transitively and fails if
    `certifiedQueueSafety` reaches `queueSafety` or `spec_entails_typeOK`.

Supplied evidence proves the propositional reading of each admitted step
over the lowered predicates. The profile does not check that `OBVIOUS` or
`BY DEF …` would succeed in TLAPS.

| Control | Layer | Expected verdict |
| --- | --- | --- |
| `<1>2` deleted, QED `BY <1>1 DEF Spec` | extraction | `missingPreservationStep` |
| `<1>1` deleted | extraction | `missingInitialStep` |
| `=> TypeOK` without prime | extraction | `preservationShape` |
| `[Dequeue]_q` | extraction; lowering | `actionMismatch`; `<1>2 Next` differs |
| `[Next]_Capacity` | extraction; lowering | `subscriptMismatch`; `<1>2 subscript` differs |
| `Init /\ [Next]_q => TypeOK'` | extraction; lowering | `invariantMismatch`; `<1>2 TypeOK` differs |
| `=> Init'` | extraction | `invariantMismatch` |
| `<1>1. TypeOK => TypeOK` | extraction | `initialMismatch` |
| QED without `DEF Spec`, without `<1>2`, or `OBVIOUS` | extraction | `qedDefinition`, `qedCitation` |
| a second initial step | extraction | `extraStep` |
| `<1>2` proved by a nested `<2>1. QED OBVIOUS` | leaf status | extracted, `<1>2` unresolved |
| steps swapped | leaf status | extracted, `<1>2` unresolved |
| `<1>2 OBVIOUS` | leaf status | extracted, admitted |

The lowering controls substitute the edited `<1>2` assertion after
extraction, so they test the lowered comparison without the name checks.

## WriteThroughCache enqueue actions

The enqueue gate replays the original `Next` in the same six SHA-256-pinned
modules and checks exact term equality for `RdMiss` and `DoWr` in its
processor scope. The terms retain the resolved binding for `p`, the reads
of the current `buf[p]`, and the source origin and key binder of the
concatenation constructor inside `Append`.

On a tuple-valued current queue the expanded `Len` choice agrees with tagged
length, and the expanded `Append` produces the tagged enqueue of the exact
pair `<<p, buf[p]>>`. The proof uses the existing interpretations at the parsed
Naturals IDs for `Nat`, `+`, `-`, `<`, `\leq` and `..`. The sequence
constructor and length choice are evaluated from their expanded terms.

The endpoint equations assume a tagged integer `QLen` and require
`entries.length < QLen`. They express `RdMiss` with its cache-miss test and
the controller update to `"waiting"`. They express `DoWr` with the cache
constructor over `Proc`, the buffer update to the original `NoVal` choice,
and the controller update to `"done"`. Both equations include the source
frame. The cache constructor uses the ordinary tagged collection policy for
the `Proc` bound. These are branch equations under the enclosing `Next`
scope, where `Proc` membership is checked by the outer quantifier.
[Importable equations](../../../Silmaril/Logic/Temporal/TLA/DataElab/WriteThroughCache/Thms.lean) ·
[Exact source regression](../../../tests/semantics/tla-temporal-source/WriteThroughCacheEnqueue.lean) ·
[Pinned action definitions](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L28-L52)
