# A table scan a field loop can call, and a repeated nested check

[The integrated machine](pds-integrate.md) decided **one** semantic condition on a decoded
query — the queried state is among the declared ones. One key, one scan, one verdict. Every
remaining conjunct of [the encoded checker's](pds-encoded-checker.md) `valid` is a condition
**per item of a list**: each rule's source and popped symbol, each edge's source, letter and
obligations. So what was missing is not another key but a **scan a field loop can call** —
one that returns to a continuation and leaves the caller's own traversal intact.

This topic builds that operation and uses it in a genuinely repeated check on the full
encoding: **every rule's source state is declared**.

[`Table.Defs`](../../../Silmaril/Computability/Pds/Table/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Table/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Table/Examples.lean)

## The operation

```lean
structure TblSite (Λ : Type) where
  park rst2 tl1 tl2 : Λ      -- park the rest of the encoding, restore it, read the count
  scan : ScanSite Λ          -- the work stacks' comparison pipeline
  cont : Λ                   -- where membership returns

theorem table_scan_run (site : TblSite Λ) (hs : TblOk M site) (k : Nat ⊕ Nat)
    (ss : List (Nat ⊕ Nat)) (bs r1 inp o : List Bool)
    (hdec : bs = encNum ss.length ++ (elemsBitsOf ss ++ r1))
    (hsplit : o.reverse ++ inp = bs) (fl : Nat) :
    ∃ j, j ≤ 5 * bs.length + 5 + scanBound (idxOf k) ss ∧
      RunsTo M j (cfg .start site.park inp o (wkey base k fl 0))
        (cfg .start site.cont [] bs.reverse (wkey base k (fl + countMatches k ss) 0))
```

Read the hypotheses as *where the caller is*: `hsplit` says only that the traversal's cursor
sits somewhere in the encoding (`o` is what has been echoed, `inp` what is left), and `hdec`
says the table is the encoding's first field. What the conclusion gives back:

* the **key is preserved** — same `k` on `key`/`keyTag`, so it can be compared against another
  table without being re-read;
* the **table and the encoding are intact** — the whole encoding, reversed, on the output
  stack: the configuration a round starts from, so the next round re-reads it;
* `flag` is increased by **exactly** the number of matches, and `countMatches_pos_iff` turns
  that into membership;
* **every other counter is untouched.** This is the part that makes the operation callable
  from a loop: the counter states are [`Work.wst`](pds-work-stacks.md) over an **arbitrary
  base**, and the round's index, skip countdown and scratch live in that base. Generalizing
  `wst`/`wkey` to a base was the enabling change — the previous statements fixed every other
  counter to empty, which is exactly what an outer traversal cannot accept.

The same operation serves the rule check below, and a scan of the declared states for an
edge's source or obligation, or for a rule's target locations, differs only in which item the
caller tees into the key.

## The machine

A **rescanning** loop, with no cursor bookkeeping at all: round `i` re-reads the encoding from
the start and checks rule `i`.

```
  decode the whole query (the grammar's own program) · complete-input check · restore
      ↓
  round i:  re-read the declared states and letters · load the rule count
            skip i rules with the compiled rule field · read rule i's source as the key
            park · restore · scan the declared states · park            (the operation)
            no match ⇒ reject · else clear, idx := idx + 1, restore, round i + 1
      ↓
  the rules are exhausted before the skip countdown ⇒ accept
```

The round's traversal is **the compiler's own**: `QLbl`'s site indices were extended with a
copy of the first three fields' sites (`rstates`, `rletters`, `rrules`, `rtargets`, `rpush`
and their number and tag sites), so `queryProgram`'s seven clauses already provide their
statements and `fRStates_valid`, `fRLetters_valid`, `fRRule_valid` are instantiations of
`listF_valid`/`prodF_valid`/`tagF_valid`. Only the finish and the reserved `QLbl.val` labels
differ from `queryProgram` — `ReadsQuery tabProgram` holds — so the syntax pass is literally
the verified decoder, and **full-input syntax rejection is preserved**: a string that does not
decode fails inside a field (`fQuery_valid_of`'s `rej`), and trailing bits are read and
rejected at the finish.

The subject list's loop dispatches to `QLbl.val .dsp`, which is `loopCtr .skip`: a tick of the
skip countdown means *read this rule plainly and come back*, an empty countdown means *this is
the item this round checks*. A failed membership **rejects immediately**, so no failure
counter is needed; a successful one bumps the index by one tick and restores.

## What is proved

| | |
| --- | --- |
| `table_scan_run` | the operation above, for **any** machine carrying the site's statements |
| `tabSite_ok`, `tabScan_ok` | this machine's instances — every hypothesis `rfl` |
| `fRStates_valid`, `fRLetters_valid`, `fRRule_valid` | the round's traversal, by instantiating the compiler |
| `locate_run` | skipping `i` items and reading item `i`'s source as the key, by induction on the subject list |
| `round_pass` | a round whose item is declared returns to the **entry configuration** with the index advanced and the encoding exactly as it found it |
| `round_fail` | a round whose item is not declared halts in `reject` |
| `round_exh` | when the index has caught up, every rule is read plainly and the machine accepts with the encoding intact |
| `rounds_run` | the induction over rounds: halts, and accepts **iff** every rule from the current index on has a declared source |
| `tabReader_decides` | on **every** bit string: halts within `tabBound \|bits\|` transitions and accepts **iff** `tabLang` — plus the accepting configuration's format |
| `tabLang_iff`, `tabLang_tokensBits` | the language in source terms: the bits decode completely, and every rule of the query they decode to has a declared source |
| `rulesScoped_of_valid`, `rulesScoped_of_wellFormed` | the conjunct is the first factor of `Checker.ruleOk`, and of `Query.wellFormed`'s rules clause |

```lean
tabLang bs = true  ↔  ∃ t, specQuery bs = some (t, []) ∧ rulesScoped (toQuery t)
rulesScoped q      =  q.rules.all fun r => decide ((Sum.inl r.source : Nat ⊕ Nat) ∈ q.states)
tabBound L         =  (L + 2) * roundBound L + (10 * L + 20)
roundBound L       =  (L + 1) * (10 * L + 44) + (40 * L + 100)
```

The bound is **cubic** in the input length: one round per rule, each re-reading the encoding
and scanning the declared states once per rule. That is the price of rescanning, and it is the
trade the slice chose — no cursor invariant, no bit counters, and the same operation reusable
unchanged.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Table/Examples.lean) runs the real `Turing.TM2`
step function in the kernel on `Encode.encQuery` encodings. A query with two rules — both
sources declared — is **108 bits**; the machine accepts in exactly **1378** transitions, a
1379th is unavailable, the input stack is empty and the output stack is the whole encoding
reversed. The round boundaries are visible: round 0 begins at step 242, round 1 at 739 and
the round that finds nothing left to check at 1252, each with **all 108 bits back on the input
stack** and the index advanced; at the two verdicts the key is the rule's source (`1`, then
`2`), the flag holds the match, and the round index has survived the scan. The same query with
the **second** rule's source undeclared rejects at the second round's verdict (step 1264, flag
empty, key `7`); with the **first** rule's source undeclared it rejects in round 0 at step
732. A fifty-bit prefix fails inside a field after 59 transitions, two trailing bits are read
and rejected at the finish after 131, and the empty string fails at once. The proved bound for
the 108-bit input is 13 964 060.

## What came next

[The clause](pds-clause.md) completes `Checker.ruleOk`: the scan was split into a comparison
pipeline and an item reader so the **alphabet** can be a table too, the table got a prelude so
it can be any field, the sweep became generic (the traversal enters as two hypotheses), and
passes now compose by a theorem — three sweeps decide every rule's source, popped symbol and
target locations. The keys then became **tagged**, and three more sweeps decide the edges'
source, letter and obligations (the last also checking `Checker.edgeNoRoot`, from the key's own
tag) in the same machine.

## What is still missing

One reusable operation and one whole conjunct. Explicitly **not** done:

1. ~~**The rest of `ruleOk`.**~~ Done in [the clause](pds-clause.md): `r.pop ∈ q.letters` by
   giving the table a prelude, and the targets by dispatching **inside** a rule against the
   same global skip countdown — no nested index after all.
2. ~~**The edge conjuncts.**~~ Done in [the clause](pds-clause.md): the key became a
   `Nat ⊕ Nat`, the tee for a tagged state is the tallying state field, and the verdict can
   test the tag — which is `Checker.edgeNoRoot` exactly.
3. **Canonicality and deduplication.** `e.targets = canon q.states e.targets` is not a
   membership test at all — it asks that a list be sorted *relative to the declared order*,
   repeats included — and `q.edges.Nodup` is a pairwise check, i.e. a scan nested inside a
   scan. Neither is attempted here; [the clause](pds-clause.md) specifies the first one
   (`canonWalk`) and [the canonicality pass](pds-canon.md) decides it, with this operation
   called from inside a nested walk.
4. **`q.final.all (· ∈ q.states)`, the queried root (`queryState.isLeft` and in scope) and
   `NoRootTargets`.** The first is this topic's shape with the final list as the subject; the
   root-scope conjunct is [the integrated machine's](pds-integrate.md), in a different machine
   — the two have not been composed into one.
5. **The solver.** Nothing here saturates anything. The operation is chosen to be what a
   saturation machine needs — a bounded membership scan callable from a loop that keeps its own
   counters — but no reachability computation is attempted.

**No validation claim, no machine reachability claim, no complexity-class claim.** One
conjunct of `Checker.valid` is decided by a verified machine with a cubic bound; that is all.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
