# The validator, complete: `Checker.valid` decided by one machine

[Deduplication](pds-dedup.md) left `Checker.valid`'s last two conjuncts — the **final states'**
scope and the **queried root** — specified but not decided. This topic decides both, as a
**ninth** and **tenth** pass of the same `Turing.FinTM2`, and with them the machine's language
is `Checker.valid` on the decoded query, exactly.

```lean
valid_iff_clauses :
  Checker.valid q = true ↔ rulesClause q = true ∧ edgeClause q = true ∧
    canonClause q = true ∧ nodupClause q = true ∧ finalClause q = true ∧ rootClause q = true

finalClause q = q.final.all fun x => decide (x ∈ q.states)
rootClause  q = q.queryState.isLeft && decide (q.queryState ∈ q.states)

clLang_valid :
  clLang bs = true ↔ ∃ t, specQuery bs = some (t, []) ∧ Checker.valid (toQuery t) = true
clLang_tokensBits_valid :
  clLang (tokensBits ts) = true ↔ ∃ q, Encode.decQuery ts = some q ∧ Checker.valid q = true
```

`clLang_tokensBits_valid` is the statement the earlier slices were building toward: on coded
token strings the machine accepts **exactly** the encodings of valid queries. The arbitrary-bit
form is `clLang_valid` with `clReader_decides`, which is a statement about *every* bit string —
so malformed input and trailing bits are rejected by the same theorem, not by a side condition.

## Two sweeps, no new machinery

Both conjuncts are the generic sweep's shape — a key per item of a field, scanned against the
declared states — so each is an instance of `Table.sweep_pass` with a new traversal and a choice
of verdict, and nothing else:

| pass | subject | keys | verdict |
| --- | --- | --- | --- |
| 9 (`s17`) | the **final states** list | the state itself, **tagged** | membership (`verdict_plain`) |
| 10 (`s18`) | the **queried state** | that one state, tagged | membership **and an empty tag** (`verdict_left`) |

The tag matters in both. A final auxiliary state and a final control root with the same index
are different keys, so the ninth pass is `x ∈ q.states` for serialized states and not for
indices. And the tenth pass's second test is `Sum.isLeft`, decided from the tag the key was read
with — no second scan:

```lean
verdict_left (hrvd : M site.rvd = flagContStmt rvdT)
    (hrvdT : M rvdT = emptyContOn .keyTag site.clrF) …
```

`Table.emptyContOn` is `flagContOn`'s mirror (an empty counter continues, a nonempty one
rejects), added for the canonicality pass's cursor and promoted here to the Table layer with its
two step lemmas. `verdict_left` is `verdict_tagged` with that one statement swapped — which is
all the difference between "this obligation must be auxiliary" and "this root must be a root"
amounts to inside the machine.

### What was actually missing

Not the verdicts: the **traversals**. Every prefix in the library stopped at the edges list, so
reaching field 5 or 6 needed the edges list itself as a *compiled* field:

```lean
fEdges s = fListAt (.ls' s .edges) (fEdge s)         -- the edges, skipped wholesale
fFinal s = fListAt (.ls' s .final) (fFState s)       -- the ninth sweep's subject
fQRoot s = fStateAt (.st' s .qs') (.sn' s .qn')      -- the queried state, read plainly

clPrefixFinal : … → RunsTo clProgram j (…lst (.ls' s .states) .l1…) (…lst (.ls' s .final) .loop…)
clPrefixRoot  : … → RunsTo clProgram j (…lst (.ls' .s18 .states) .l1…) (…sw .s18 .dsp…)
```

Four compiled fields and the final list's count for the ninth sweep; five compiled fields for
the tenth, whose subject is a single state rather than a list — so its two traversal obligations
(`rootLocate`, `rootExhaust`) are proved directly instead of through the list helpers, with the
skip countdown deciding whether the dispatch reads the state as the key or plainly.

```
clBound L = 8 * clSweep L + cnSweep L + ddSweep L + (10 * L + 20)
```

Two more sweeps at the same per-sweep bound: uniform, explicit and still **quintic** in the
input length (the deduplication pass dominates), for arbitrary bits.

## The continuation, stated

```lean
clPassAll (h : specQuery bs = some (t, [])) :
  Pass clProgram bs (QLbl.lst (.ls' .s1 .states) LPos.l1) (QLbl.sw .s18 .acc)
    (8 * clSweep bs.length + cnSweep bs.length + ddSweep bs.length) (clLang bs)

clReady (h : clLang bs = true) :
  ∃ j, j ≤ clBound bs.length ∧
    runSteps clProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      = some (hlt .accept bs [] noCtr)
```

A `Pass` hands its successor **exactly** the configuration it was given — the encoding on the
input stack, every counter clear — so the ten passes are an interface, not a closed machine:
`Table.Pass.seq` takes `clPassAll` and a further `Pass` to their conjunction, and the one clause
a continuation replaces is the acceptance at `.sw .s18 .acc`. `clReady` is the same fact at the
machine's own entry: on an accepted input the halted configuration is the input, intact.

### The next interfaces, exactly

A saturation pass would need, in this order:

1. **Its own site copies.** A new `Sweep` tag per traversal copy (the pattern of `s7`–`s18`),
   its field sites in `Grammar.Defs` and its clauses in `clProgram` — the generic bookkeeping
   (`clr0`, `park`, `rst2`, `tl1`/`tl2`, `rvd`, `clrF`/`clrK`/`clrKT`, `inc`, `rstA`,
   `dupI`/`cpI`, `exh`, `xclr`, `xrst`) is already written for every tag.
2. **`.sw .s18 .xrst`** re-routed from `.sw .s18 .acc` to that copy's entry, which is the only
   edit to an existing clause the composition needs.
3. **A mutable work area.** Every pass so far *reads*: it leaves the encoding and the counters
   as it found them. Saturation has to accumulate a set of derived obligations, which this
   machine has no stack for — a new `Stk` member, outside `clReader`'s current stack set, and
   its own frame theorems. **That is new machinery, not a new instance of the sweep.** [The work
   store](pds-store.md) builds that machinery as a separate `FinTM2` — a mutable table of
   serialized edge records with a verified lookup and append-if-absent — and states exactly what
   embedding it into this machine would still take. [The preflight](pds-preflight.md) now
   splices this machine's success halt into an arbitrary downstream machine.

Side conditions a solver needs that are *not* in `Checker.valid` — that the saturation fixed
point exists within the bound it runs to, and that the stack language it decides is the one the
query asks about — are **not** stated here and are not consequences of anything in this slice.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Clause/Examples.lean) runs the real `Turing.TM2`
step function in the kernel. In every example the machine's verdict **is** `Checker.valid` of
the decoded query.

| query | what it is | verdict | transitions |
| --- | --- | --- | --- |
| `q1` | every condition holds (120 bits) | **accepted** | 11133 |
| `q18` | no edges, **no final states**, a declared root (22 bits) | **accepted** | 760 |
| `q19` | the queried state is **declared but auxiliary** | rejected: the tag | 851 |
| `q20` | the queried state is a **root that was never declared** | rejected: membership | 934 |
| `q21` | a final state outside the declarations | rejected: the ninth pass | 905 |
| `q22` | a declared final state, and a second one that is not | rejected: the ninth pass | 1688 |
| `q12` | no edges, and an undeclared queried state | **rejected** (was accepted) | 497 |

`q12` is the case the previous slice named as still undecided: it satisfied the first four
conjuncts, `Checker.valid` rejected it, and the machine accepted it. It is now rejected, by the
tenth pass. The other accepting runs grow by the two sweeps (`q7` 6118, `q10` 5835, `q14` 8221,
`q16` 6320) and every earlier **rejection** is unchanged — 792, 4496, 5575, 5925, 5931, 3474,
3159, 4915, 4972, 8127, and 48 and 144 for syntax — because the new passes run last.

## What this is, and what it is not

A `Turing.FinTM2` that decides `Checker.valid` of the decoded query on every bit string, with an
explicit uniform polynomial transition bound, the input preserved at acceptance, and a composed
`Pass` interface for a continuation.

**Not** claimed, and not proved anywhere in this repository:

1. **The reachability checker.** `Checker.valid` is the *well-formedness* of a query. Deciding
   whether the queried configuration is accepted — the saturation — is a different machine, and
   this slice does not start it.
2. **Any complexity-class statement.** No EXPTIME claim, no membership of an alternating
   pushdown problem in any class, and nothing about the relationship between the bound above and
   the size of a system's reachability problem.
