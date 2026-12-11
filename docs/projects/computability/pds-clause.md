# A complete validator clause: the rules' and the edges' membership conditions

[The table scan](pds-table-scan.md) decided **one** of a rule's three conditions. This topic
decides [the checker's](pds-encoded-checker.md) `ruleOk` **in full** for every rule, and then
the edges' membership conditions — source, letter, and every obligation, the last with a
**tagged** key — for every edge of a complete query encoding. Six composed passes in **one**
`FinTM2`, and the composition is a theorem, so the next clause is wiring.

```lean
Checker.ruleOk states letters r =
  decide ((Sum.inl r.source : Nat ⊕ Nat) ∈ states) &&   -- the source is a declared state
  decide (r.pop ∈ letters) &&                           -- the popped symbol is a letter
  r.targets.all fun tg =>                               -- every target's control location
    decide ((Sum.inl tg.location : Nat ⊕ Nat) ∈ states) --   is a declared state

Checker.edgeOk states letters e =
  decide (e.source ∈ states) &&                         -- ① the source is declared (tagged!)
  decide (e.letter ∈ letters) &&                        -- ② the letter is declared
  decide (e.targets = canon states e.targets) &&        -- ③ the obligations are canonical
  Checker.edgeNoRoot e                                  -- ④ every obligation is auxiliary

clLang bs = true ↔ ∃ t, specQuery bs = some (t, []) ∧
                     rulesClause (toQuery t) ∧ edgeClause (toQuery t)
rulesClause q    =  q.rules.all (Checker.ruleOk q.states q.letters)
edgeClause q     =  q.edges.all fun e => decide (e.source ∈ q.states) &&
                      decide (e.letter ∈ q.letters) &&
                        e.targets.all fun x => decide (x ∈ q.states) && x.isRight
```

**What the edge clause is, exactly.** ① and ② are `edgeOk`'s first two conjuncts, decided as
they stand. `x.isRight` is `edgeOk`'s fourth conjunct, `Checker.edgeNoRoot e`, decided as it
stands — from the key's own **tag**, with no second scan. `decide (x ∈ q.states)` is **not**
`edgeOk`'s third conjunct: it is a *consequence* of canonicality (`Thms.canon_subset`), so a
valid query still passes (`edgeClause_of_valid`), but scope is strictly weaker than
canonicality, which also fixes the obligations' order and multiplicity. Canonicality itself is
**not decided here**; see *Canonicality, as a specification* below.

Those are exactly the conditions the definition imposes. **There is no alphabet check for a
target's pushed word**: neither `Checker.ruleOk` nor `Checker.valid` nor
`Encode.Query.wellFormed` constrains the replacement symbols, so there is nothing there to
decide. What is here is one check per rule for the first two conditions and one per **target of
each rule** for the third.

[`Clause.Defs`](../../../Silmaril/Computability/Pds/Clause/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Clause/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Clause/Examples.lean)

## Passes, and why they compose

```lean
def Pass (M) (bs) (entry exit : Λ) (B : Nat) (P : Bool) : Prop :=
  ∃ j c, j ≤ B ∧ runSteps M j (cfg .start entry bs [] (loc 0 0 0 0 0)) = some c ∧
    (P = true → c = cfg .start exit bs [] (loc 0 0 0 0 0)) ∧
    (P = false → Halted M c ∧ accepts c = false)

theorem Pass.seq : Pass M bs e₁ e₂ B₁ P → Pass M bs e₂ e₃ B₂ Q → Pass M bs e₁ e₃ (B₁+B₂) (P && Q)
theorem Pass.decides (h : Pass M bs e₁ eacc B P) (hacc : M eacc = acceptStmt) : …
```

A pass reads the whole encoding and either hands the next pass **exactly the configuration it
was given** — the encoding on the input stack, every counter clear — or halts in `reject`.
That is the whole interface: `Pass.seq` chains, `Pass.decides` finishes, and the machine of
this topic is `(pass1.seq pass2).seq pass3 |> decides`. A future clause adds a pass; nothing
about the existing ones is re-proved.

## A sweep is a pass

```lean
theorem sweep_pass (site : SwSite Λ) (hs : SwOk M site) (htbl : TblGenOk M site.tbl enc cost ix tg)
    … (hlocate : ∀ i ki, ks[i]? = some ki → ⟨a run from the entry to the scan's park⟩)
      (hexhaust : ⟨a run from the entry to the sweep's end⟩) :
    Pass M bs site.entry site.next ((ks.length + 1) * (swRound …)) (ks.all ok)
```

Round `i` of a sweep locates the `i`-th item the condition applies to, reads its key, calls
[the table scan](pds-table-scan.md), and either advances the index or **rejects immediately**.
Only locating an item differs between conditions, and it enters through two hypotheses — so a
new condition is a new traversal and nothing else. The walk over the subject list is itself
proved once (`locate_gen`, `exhaust_gen`), for items that may carry **several** keys: a rule's
targets.

## Table selection

```lean
structure TblGenSite (Λ) where park rst2 pre tl1 tl2 : Λ; cmp : CmpSite Λ; cont : Λ
structure TblGenOk M site enc cost ix tg : Prop where … hitem : ItemOk M site.cmp.entry … …
```

Which table a scan reads is **where it is in the encoding** plus **how one item is read**:

* the **declared states** are the encoding's first field, so the scan starts right after the
  restore, and its items are serialized states (`Work.itemOk_stateAt`);
* the **alphabet** is the second, so a *prelude* — a run, supplied as a parameter — reads the
  states field first, and its items are bare unary numbers (`Work.itemOk_num`), whose tag is
  zero, which is why `Sum.inl n` is the key that matches them.

To make that possible the scan itself was split: `Work.CmpSite`/`CmpOk` is the comparison
pipeline — dispatch, duplicate and restore the key, compare index and tag, record, clear — and
`Work.ItemOk` is reading one item. `item_run_gen` and `scan_run_gen` are proved against those,
and the state-table statements of [the work stacks](pds-work-stacks.md) are re-derived as
instances, so nothing downstream changed.

## The machine

Three sweeps over three site-indexed copies of the grammar's first fields:

| sweep | subject | key | table |
| --- | --- | --- | --- |
| 1 | the rules | `r.source` | the declared states |
| 2 | the rules | `r.pop` | the **alphabet** (prelude: the states field) |
| 3 | the rules' **targets** | `tg.location` | the declared states |

The third and sixth sweeps dispatch **inside** an item — at each target of a rule, at each
obligation of an edge — against the **same global skip countdown**, so the keys of one item are
its targets (or obligations) and no nested index is needed: the inner counter `c1` carries the
inner count while `c0` carries the outer one (`Table.locTI`). The fourth and sixth sweeps read
a **serialized state** as the key with the tallying state field, so its tag lands on `keyTag`:
that is what makes `inr 1` a different key from `inl 1`, and what the sixth sweep's verdict
tests. Only the finish and the reserved `QLbl.sw` labels differ from `queryProgram`, so
`ReadsQuery clProgram` holds and the decoder — including **full-input syntax rejection** — is
inherited.

### Tagged keys, through the machinery

`Table.sweep_pass` now takes its key list as `List (Nat ⊕ Nat)` and its verdict as two
hypotheses (`hgood`/`hbad`), with two instances supplied: `verdict_plain` (membership) and
`verdict_tagged` (membership **and** a right tag, i.e. `edgeNoRoot`). A round's counter states
carry the key's tag (`Table.locT`, `Table.vflT`) and the bookkeeping clears it
(`SwOk.hclrKT`), so the rules sweeps are the tag-zero instances of the same theorems.

## What is proved

| | |
| --- | --- |
| `clReader_decides` | on **every** bit string: halts within `clBound \|bits\|` and accepts **iff** `clLang`, with the encoding intact at acceptance |
| `clLang_iff`, `clLang_tokensBits` | the language in source terms, and against `Encode.decQuery` |
| `tupleClause_rulesClause` | what the machine decides **is** `Checker.ruleOk` for every rule |
| `tupleEdges_edgeClause` | and the edge clause for every edge |
| `rulesClause_of_valid`, `edgeClause_of_valid` | both follow from `Checker.valid` — so every valid query's encoding is accepted |
| `pass1` … `pass6` | the six sweeps, each a `Pass` |
| `verdict_plain`, `verdict_tagged` | the two verdicts: membership, and membership with a right tag |
| `canon_subset`, `canon_sublist`, `canon_dup`, `canonWalk_iff` | canonicality, as a specification |
| `Pass.seq`, `Pass.decides`, `Pass.mono` | the composition |
| `sweep_pass`, `locate_gen`, `exhaust_gen` | the generic sweep and the walk over a subject list |
| `table_scan_gen`, `tblStates_ok`, `tblLetters_ok` | table selection, and this machine's two tables |
| `item_run_gen`, `scan_run_gen`, `itemOk_stateAt`, `itemOk_num` | the scan, generic in its item reader |

```lean
clStep L  = (L + 1) * (2 * L + 2) + (8 * L + 12)    -- one item, skipped or checked
clLoc L   = (L + 2) * clStep L                      -- locating the item a round checks
clRound L = swRound L (clLoc L) (2 * L + 2)         -- a round: locate, scan, bookkeeping
clSweep L = (L + 1) * (clRound L + (3 * L + 4))     -- a round per item, and the handover
clBound L = 6 * clSweep L + (10 * L + 20)           -- six sweeps, after the decode
```

The bound is a **uniform explicit polynomial** — quartic — because every per-item cost is
bounded by the whole input length and then multiplied by the number of items; the actual runs
are far smaller (6234 transitions on a 120-bit encoding whose bound is 2 790 438 848). The
rescanning design is what buys the loose bound: no cursor invariant, no bit counters, and the
same operation reused six times.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Clause/Examples.lean) runs the real `Turing.TM2`
step function in the kernel. A query with two rules and an edge — every condition holding — is
**120 bits**, accepted in exactly **6234** transitions, a 6235th unavailable, with the encoding
intact on the input stack and the output stack empty. Five failures are rejected in five
different sweeps, which the step counts show: a bad **rule source** at 792, a bad **edge
source** at 4496, a bad **edge letter** at 5575, an obligation that is a **control root** at
5925, and an obligation whose index is declared **with the other tag** at 5931.

The last two are the tagged mismatches. `inl 1` *is* among the declared states — the membership
scan finds it — and the round still rejects, on the key's tag; that query even passes
`Encode.Query.wellFormed`, which has no auxiliary-state condition, while `Checker.valid` and
this machine reject it. `inr 1` shares its index with the declared `inl 1` and is simply not
it. A forty-bit prefix fails inside a field after 48 transitions and two trailing bits are
rejected at the finish after 144.

## Canonicality, as a specification

`Checker.edgeOk`'s third conjunct is `e.targets = Saturation.canon q.states e.targets`, where
`canon states T = states.filter (· ∈ T)`. It is **not** decided here, and it is not the scope
check that is:

```lean
canon_subset   : T = canon states T → ∀ x ∈ T, x ∈ states     -- scope follows
canon_sublist  : T = canon states T → T.Sublist states        -- and the order
canon_dup      : ∃ states T, T = canon states T ∧ ¬ T.Nodup   -- but not duplicate-freedom

def canonWalk (T : List (Nat ⊕ Nat)) : List (Nat ⊕ Nat) → List (Nat ⊕ Nat) → Bool
  | [], rest => rest.isEmpty
  | q :: qs, rest =>
      if q ∈ T then (match rest with
                     | [] => false
                     | r :: rs => decide (r = q) && canonWalk T qs rs)
      else canonWalk T qs rest

canonWalk_iff : canonWalk T states rest = true ↔ rest = canon states T
```

So the conjunct is exactly a **lockstep walk**: read the declared states, test each for
membership in the obligation list, and when it is a member require it to be the obligation
list's next element. [That walk is now a seventh pass of this machine](pds-canon.md), with a
cursor instead of a consumed list; `canon_dup` was the trap it had to avoid, and the computed
examples there show it does.

## What is still missing

One clause of `Checker.valid`, and the operation that decides any membership condition.
Explicitly **not** done:

1. ~~**Edge canonicality**~~ (`e.targets = canon q.states e.targets`): specified above
   (`canonWalk_iff`) and since **decided**, by the lockstep walk of
   [the canonicality pass](pds-canon.md).
2. **Edge deduplication** (`q.edges.Nodup`): a scan nested inside a scan — comparing whole
   edges, not single keys — and not attempted.
3. **`q.final.all (· ∈ q.states)`** and the **queried root** (`queryState.isLeft` and in
   scope): both are this topic's shape with the final list, or the single queried state, as the
   subject; each needs its own traversal copy reaching field 5 or 6. `NoRootTargets` for edges
   **is** decided (sweep six is `edgeNoRoot` per obligation); the solver's own
   `NoRootTargets` on rules' targets is a different statement and is not.
4. **The solver.** Nothing here saturates anything.

**No validation claim, no machine reachability claim, no complexity-class claim.** Two of
`Checker.valid`'s conjuncts are decided here, and a third (the edges') except for its
canonicality — which [the next slice](pds-canon.md) decides — and the edge list's
deduplication, by a verified machine with an explicit polynomial bound; that is all.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
