# One machine: decode a query, then check the root scope

[The grammar compiler](pds-grammar-compiler.md) gave a machine that reads the encoded query;
[the work stacks](pds-work-stacks.md) gave the operations a semantic check needs and a
validator for one conjunct on its own input shape. This topic puts them in **one**
`Turing.FinTM2`:

```lean
intLang bs = true  ↔  specQuery bs = some (t, []) ∧
                      (toQuery t).queryState ∈ (toQuery t).states
```

— syntactically complete query encodings whose queried state is among the declared states.
That is [the encoded checker's](pds-encoded-checker.md) root-scope conjunct, decided on the
real encoding by the real decoder, with no second decoder and no Lean function called from
outside the machine.

[`Integrate.Defs`](../../../Silmaril/Computability/Pds/Integrate/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Integrate/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Integrate/Examples.lean)

## How it is wired: tee two sites, then replay

The machine is the decoder's own program over the decoder's own label type, with three local
changes and one new traversal:

* **teed at two labels.** At `QLbl.tag .qs .p2` and `QLbl.num .qn .p2` — the queried state's
  tag pair and its number — the statements are the *tallying* ones, so reading that field also
  leaves its tag on `keyTag` and its index on `key`. Nothing else changes: control flow, echo
  and the other six fields are the decoder's, and their validity is the compiler's own
  combinator re-applied (`iStates_valid`, …, each hypothesis `rfl`).
* **a completeness check and a restore at the finish.** `QLbl.done` pops the input once —
  anything left over **rejects**, which is `decQuery`'s own requirement — and then
  `QLbl.val .rst` runs `Work.restoreStmt`, moving the echoed encoding back onto the input
  stack in its original order.
* **a second traversal** over the labels `QLbl` reserves for it: the declared-states list is
  re-read, each item compared against the key by the work stacks' scan, whatever input remains
  is echoed back onto the output stack, and the flag decides.

This is the route the slice was asked to prefer: instrument the existing forward parser at the
two sites that matter rather than verify a second, reverse decoder to extract a field. The
copy/restore is there, and it bought the **field-routing interface** below.

## The reusable interface this produced

```lean
structure ScanSite (Λ : Type) where sloop it1 it2 in1 in2 dupK … fin : Λ
structure ScanOk (M : Λ → TM2.Stmt alph Λ St) (site : ScanSite Λ) : Prop where …
```

[The work stacks'](pds-work-stacks.md) membership loop — `item_run_at`, `scan_run_at`,
`scan_fail_at` — is now proved **once** against `ScanOk`, for an arbitrary machine over the
grammar's stacks. The standalone validator provides `scopeSite`, this machine provides
`intSite`, and an edge or rule scan will provide its own: the loop is not re-proved, only
instantiated. `Work.restoreStmt` and `Work.shiftStmt` are the replay stages, each with an exact
count and a frame.

## What is proved

| | |
| --- | --- |
| `pass1_run` | the seven fields read, the queried state tallied, the echo exact, control at the finish with the suffix unread |
| `pass1_fail` | a malformed query halts in `reject` inside a field, within `16·\|bits\| + 8` |
| `pass2_run` | decode, completeness check, restore, scan — arriving at the verdict with the **whole encoding reversed on the output stack**, the input empty, the key intact and the flag holding the match count |
| `intReader_decides` | **on every bit string**: halts within `intBound \|bits\| = (\|bits\|+4)(10·\|bits\|+60)` and accepts **iff** `intLang` |
| `intReader_format` | the handover: on acceptance, input empty, output the encoding reversed, key stacks holding the queried state, every other work stack empty but the flag |
| `iStates_valid` … `iStack_valid`, `intSite_ok` | the decoder's fields and the scan site, for this machine |

The bound is quadratic because the scan compares the key against each declared state; the two
traversals and the restore are linear.

## Three rejections, three places

* **malformed** — fails inside a field (`pass1_fail`): a 70-bit prefix of a 78-bit encoding
  rejects after **88** transitions;
* **incomplete** — trailing bits are read and rejected **at the finish**: two extra bits reject
  after **98**;
* **out of scope** — a syntactically perfect encoding runs **both** traversals and rejects at
  the verdict after **343**.

`Examples` exhibits the third with a query that `decQuery` returns *and* that passes the
checker's `Query.wellFormed`, whose queried state `inr 5` simply was never declared. The fully
scoped query is accepted in exactly **281** transitions, against a proved bound of 68880.

## What is available for the next conjunct

`intReader_format` is the contract: after acceptance the output stack holds the whole encoding
reversed, so one more `Work.restoreStmt` replays it on the input; the key stacks still hold the
queried state; `item`, `aux`, `bak` and their tags are empty, and the three nesting counters
are free. A second conjunct is therefore: clear the flag, restore, and run another
`ScanOk`-instantiated loop over the field it needs.

## What came next

[The table scan](pds-table-scan.md) turns the second traversal into an **operation a field
loop can call**: the work-stack counter states were generalized over an arbitrary base, so a
scan preserves an outer traversal's own counters, and a rescanning round loop uses it to decide
a genuinely repeated conjunct — every rule's source state is declared — on the full encoding.
The two conjuncts live in two machines and have not yet been composed into one;
[the clause](pds-clause.md) then decided all of `Checker.ruleOk`, and the edges' membership
conditions, as six composed passes, and its `Pass` interface is what a composition with this
machine's root check would use — that composition still needs a traversal reaching field 6,
which does not exist yet.

## What is **not** claimed

This decides **one** conjunct. `Query.wellFormed` (edges deduplicated, each edge's source,
letter and obligations in scope, each obligation list canonical, each rule's source and popped
symbol declared) and the solver's side conditions are strictly stronger and are **not**
checked; an accepted string is not a validated query. Nothing here decides reachability, and
there is no complexity-class claim. The remaining conjuncts need per-field scans of the rule
and edge lists — the same loop at new sites — plus, for deduplication, a nested scan.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
