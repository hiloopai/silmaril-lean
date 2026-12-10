# Packing a raw query on a machine: declaration and letter records

[`Raw`](../../../Silmaril/Computability/Pds/Raw/Defs.lean) specifies the raw query boundary:
`rawQuery` decodes the Boolean transport and `Encode.decQuery`, and `rawFrame` applies
`Checker.valid` and lays the decoded regions out as `Store.queryFrame` does. The prepared query
machine [`query_machine`](pds-store.md) starts from those regions. This topic is the machine
that **writes** them from the actual bits. Its first tranche writes the first and fourth regions,
the declaration records and the letter records, and stops at an exact continuation.

## What runs

`Pack.packProgram` is a `Turing.TM2` program. Its stacks are `Grammar.Stk ⊕ Dst`: the input,
echo and counter stacks of the [compiled query grammar](pds-grammar-compiler.md), with that
grammar's alphabets, plus two record stacks `decl` and `letr` over `Store.WSym`. It is bundled
as the `FinTM2` `Pack.packer`, whose input alphabet is `Bool`, so `Turing.initList packer bs` is
its entry configuration (`packer_initList`).

| phase | labels | what it does |
| --- | --- | --- |
| declarations | `.q l`, the grammar's own | #7500's list, tag and number kernels read the declared states, echoing the bits reversed |
| record writer | `.cv .decl` | one echoed bit pair per transition becomes one token on `decl`, with a separator after each terminator `s` |
| prefix stripper | `.sp .decl` | drops the list's length prefix (`u…u s` and its separator) and jumps to the letter list's entry |
| letters | `.q l` | #7500's letter list |
| writer, stripper | `.cv .letr`, `.sp .letr` | the same two statements on `letr`, jumping to the **rule list's entry** |

At the grammar's labels the program is `Wire.extStmt (qStmt l)`, and `qStmt l` is
`queryProgram l` relabelled into the packer's labels. Only the two list loops are re-routed, so
that they exit to the writer. The fields' runs therefore come from the existing validity proofs.
The program uses the `Grammar.unaryF_valid`, `tagF_valid` and `listF_valid` combinators at the
packer's labels, so no second decoder is written.

### Why the writer reads the echo

A field echoes the bits it consumes onto the output stack, reversed. Popping that echo one pair at
a time gives the list's tokens last first, and pushing each onto a record stack puts them back in
order. Separators are pushed before terminators, so the stack ends up as `Store.splitToks` of the
list's tokens. The declaration and letter elements each end in exactly one `s`, so `splitToks` of
the elements is the record store (`Store.splitToks_states`, `splitToks_letters`). Only the length
prefix is extra. It sits on top, where the stripper removes it.

The writer is one statement for both lists. `write_run` is the reusable form: for any list
`encNat n ++ body` whose element tokens split into `store`, it goes from the echo to `store` on
the chosen stack, on top of whatever that stack already holds, at the next field's entry, in
`writeCost (encNat n ++ body).length n = |tokens| + 1 + (n + 1)` transitions.

## The wiring

[`Wire`](../../../Silmaril/Computability/Pds/Wire/Defs.lean) extends a machine with stacks of
another alphabet. `extAlph Γ Δ` keeps the old stacks' alphabets on the `inl` summand and gives the
new stacks `Δ`. `extStmt` runs a statement on the `inl` summand, and `relabel` renames jump
targets. The theorems are proved for arbitrary machines:

```lean
stepAux_extStmt : TM2.stepAux (extStmt Δ q) v (extStk S E) = extCfg E (TM2.stepAux q v S)
runs_running    : Embeds P M M' → (∀ l, ¬ P l → M l = halt)       →
                  RunsTo M k c c' → c'.l ≠ none → RunsTo M' k (extCfg E c) (extCfg E c')
runs_halted     : Embeds P M M' → (∀ l, ¬ P l → M l = goto self)  →
                  RunsTo M k c c' → c'.l = none → RunsTo M' k (extCfg E c) (extCfg E c')
```

Where the original machine halts at the extended machine's own labels, a run that ends running
cannot have passed through one of them. Where it stays put there, a run that ends halted cannot
have passed through one. So both runs carry over with the **same step count** and the new stacks
untouched. The packer uses two grammar-side machines, `gHalt` for success runs and `gStay` for
rejection runs. Both agree with `qStmt` at every grammar label, so the same validity proof serves
both.

## What is proved

| theorem | statement |
| --- | --- |
| `pack_run` | on **any** bits whose two fields parse (`specHead bs = some ((xs, cs), rest)`): exactly `packCost xs cs` transitions to the rule list's entry, `rest` on the input, the echo empty, the counters empty, `stateStore xs` on `decl` and `letterStore cs` on `letr` |
| `pack_encQuery` | from `tokensBits (encQuery q)`: the same, with `tokensBits (tailToks q)` (the encoding of the rules, edges, finals, queried state and stack word) left unread |
| `pack_rawQuery` | from any `bs` with `rawQuery bs = some q` (`rawQuery_bits`: such `bs` **is** `tokensBits (encQuery q)`) |
| `pack_rawFrame` | when `rawFrame bs trailer = some frame`, the run's `decl` and `letr` records are exactly `frame`'s declaration region and letter region, with the rest of the frame spelled out |
| `pack_reject` | when either field fails to parse (odd, truncated or malformed), the run halts in `reject` within `3 · |bs| + 3` transitions, inside the field, by #7500's own rejection run |
| `packCost_le` | `packCost xs cs ≤ 3 · |bits of the two fields| + 2` |

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Pack/Examples.lean) steps the real `TM2.step` in the
kernel on actual `encQuery` bits:

| input | result |
| --- | --- |
| `Integrate.Examples.q1`, 78 bits | rule-list entry at **42** = `packCost`, records `l s ·  r s ·` and `s ·`, echo empty, later fields' bits unread |
| three declarations (`inr 2`, `inl 1`, `inr 1`), letters `3, 0` | the records spelled out token by token |
| no declarations, no letters | empty record stores, 12 transitions |
| `q1` cut at 9 bits (inside the declarations) | `reject` at 11, nothing written |
| `q1` cut at 17 bits (odd, inside the letters) | `reject` at 32, declarations already written |
| `q1` cut at 20 bits (exactly the two fields) | handover with no bits left; nothing later is claimed |
| a `00` where a tag pair belongs | `reject` at 7 |
| `Raw.Examples.qValid` | the run's `decl` equals the frame prefix `rawFrame` packs |

## The rule region (second tranche)

The rule list is the first nested field: rules on counter `c0`, each rule's targets on `c1`, and
each target's replacement word on `c2`. The packer reads it with #7500's kernels at the
grammar's own labels (`fPRules_valid`, assembled from `unaryF_valid`, `prodF_valid` and
`listF_valid`). Only the rule list's loop exit is re-routed, to a **plain token writer** `.tk`.

**The region it writes.** `Store.genFrame`, and therefore `Raw.preparedRegions`, lays the rules
out as `(encListWith encRule sys.rules).map WSym.tok`: the counted canonical rule list, token for
token. That region has no record separators, no marks and no framed replacement words, and the
repository defines no other rule-list store. The framing of replacement words is something
`wProgram`'s rule-list driver does **at run time**: its rule slice cuts each word out by its own
unary count. So the packer writes exactly `ruleRegion rules := (encListWith encRule rules).map
WSym.tok`, which is the frame's own region (`pack3_rawFrame`). Writing any marks here would make
it a different region from the one the prepared machine reads.

`tok_run` is the generic writer: one echoed pair becomes one token per transition, with no
separator and no prefix stripping, because the count belongs to the region.

| theorem | statement |
| --- | --- |
| `rules_phase` | from the first tranche's exit (any record stacks `E`) with `specRules bs = some (rs, rest)`: exactly `ruleCost rs` transitions to the **edge list's entry**, `ruleRegion (rs.map toRule)` on the rule stack, every other record stack unchanged, `rest` unread, echo and counters empty |
| `rules_reject` | a malformed, odd or truncated rule list halts in `reject` inside it within `2 · |bs| + 2`, with the records written so far kept |
| `pack3_run`, `pack3_encQuery`, `pack3_rawQuery` | the two tranches composed from raw bits; the unread suffix is `tokensBits (edgeTailToks q)` |
| `pack3_rawFrame` | the three record stacks are exactly `rawFrame`'s declaration, rule and letter regions |
| `pack3_reject` | malformed declarations, letters or rules reject within `3 · |bs| + 4` |
| `ruleCost_le` | at most three transitions per rule-list bit, plus one |

The kernel regression uses a `Checker.valid` query with two rules. The first rule has **two
targets**: one pushes the replacement word `[0, 1]` and one pushes nothing. The second rule
pushes `[1]`. From its 128 raw bits the machine reaches the edge list's entry in exactly 169
transitions, with the rule region spelled out token by token and equal to the slice `rawFrame`
packs.

| input | result |
| --- | --- |
| cut at 60 bits (inside a target) | `reject` at 97; declarations and letters written, rule stack empty |
| cut at 61 bits (odd length) | `reject` at 98 |
| cut at 88 bits (inside the last replacement word) | `reject` at 133 |
| cut at 92 bits (exactly after the rules) | hands over with no bits left |
| an `l` token where a rule's source number belongs | `reject` at 74 |

## The edge region (third tranche)

`edgeStore es = storeSyms (es.map encEdge)` puts a separator after each **whole** edge. Each
edge contains several terminators, so `splitToks` of a list echo is wrong, and the reversed echo
cannot recover the boundaries without lookahead. So the edge writer runs once per edge,
following the plan the second tranche recorded:

| step | label | what it does |
| --- | --- | --- |
| count | `.q (.lst .edges .l1/.l2)` | #7500's count kernels tick `c0`; the count's exit is re-routed to `.ez` |
| drop | `.ez` | pops the count's echo, since `edgeStore` has no count |
| loop | `.q (.lst .edges .loop)` | #7500's `loopCtr` on `c0`; when exhausted it goes to `.ef` instead of the finals |
| one edge | `.q (.tag .es …)` … | source, letter and counted obligation list read by #7500's kernels (`fPEdge_valid`); the obligation list's exit is re-routed to `.ew` |
| scratch | `.ew` | `tok_run`: the edge's echo onto `tmp`, tokens in order |
| accumulate | `.ex` | `xfer_run`: `tmp` reversed onto `acc`, then one separator, then back to the loop |
| restore | `.ef` | `xfer_run`: `acc` reversed once more onto `edge`, which restores record order, then the final-state field's entry |

A record transfer carries the symbol it moves in the machine state across one transition.
`symSt` and `stSym` code the four tokens and the separator into `Grammar.St`; `Plain` names the
symbols for which the round trip is exact.

The edge list's count, loop and exit are re-routed, so the list is not a single #7500 `listF`
field. `loop_run` is proved by induction over the loop. Each edge's run is #7500's own, carried
over by `runs_running` and `runs_halted`.

| theorem | statement |
| --- | --- |
| `edges_phase` | from the rule tranche's exit (any records `E` with empty scratch and accumulator) and `specEdges bs = some (es, rest)`: exactly `edgesCost es` transitions to the **final-state field's entry** (`.q (.lst .final .l1)`). `edgeStore (es.map toEdge)` is on the edge stack, every other record stack is unchanged, `rest` is unread, and the echo and counters are empty |
| `edges_reject` | a count that does not parse rejects at once (`prefix_reject`, at most `|bits| + 1` transitions); an edge that does not parse rejects inside #7500's run of it. Overall within `4 · |bits| + 4` |
| `edgesCost_le` | at most four transitions per edge-list bit |
| `pack4_run`, `pack4_encQuery`, `pack4_rawQuery` | all three tranches composed from raw bits; the unread suffix is `tokensBits (finalTailToks q)` |
| `pack4_rawFrame` | the declaration, edge, rule and letter stacks are exactly `rawFrame`'s four regions |
| `pack4_reject` | malformed declarations, letters, rules or edges reject within `4 · |bits| + 7` |

**The input as read, not as validated.** The records are `encEdge` of the edges in input order.
Obligation lists keep their order and their duplicates; nothing is canonicalized or
deduplicated. `Checker.valid` is a later phase. The kernel regression packs a query that is
deliberately **invalid**, and its records keep the invalidity.

| input | result |
| --- | --- |
| three distinct edges: obligations `[inr 0, inl 1]` (out of declaration order), `[]`, `[inr 0, inr 0]` (duplicate), 148 raw bits | final-state entry at exactly **301** = cost; all four regions checked; scratch and accumulator empty; the edge records spelled out token by token |
| a `Checker.valid` query with two edges, one with no obligations | the edge stack equals the slice `rawFrame` packs |
| cut at 76 / 77 bits (inside the first edge's obligations, even and odd) | `reject` at 147 / 148; earlier regions written, no edge record |
| cut at 90 / 105 bits (inside the second / third edge) | `reject` at 162 / 204 |
| cut at 130 bits (exactly after the edges) | hands over with no bits left, edge region written |
| an `l` inside the edge count | `reject` at 132 |
| count 1, then `u` where the source tag belongs | `reject` at 140 |

## The whole syntax (fourth tranche)

The last three fields reuse the writers that already exist. Each re-routes exactly one
continuation of #7500's grammar:

| field | re-routed label | writer | region |
| --- | --- | --- | --- |
| finals | `.lst .final .loop` exits to `.cv .fin` | `write_run` (record writer and prefix stripper; the stripper continues at `.q (.tag .qs .p1)`) | `stateStore q.final` |
| queried state | `.num .qn .p2` exits to `.cr` | `cvGen .root .cr …`: the same record writer with **no** stripper, since a single state has no count | `stateStore [q.queryState]` |
| stack word | `.lst .stack .loop` exits to `.tw` | `tok_run`, as for the rules, because the region is the counted token list itself | `wordSyms q.stack` |
| finish | `.done` | `finishTo .ok`: #7500's complete-input check, continuing to `ok` instead of halting | — |

`ok` is the **syntax-success** label. Since the assembly tranche, it is also where the assembly starts.

| theorem | statement |
| --- | --- |
| `pack_full_run` | for **any** `bs` with `rawQuery bs = some q`: exactly `fullCost q` transitions from the initial configuration on `bs` (`packer_full_run`: from `Turing.initList packer bs`) to `ok`. Every region is on its record stack (`recsAll q`), the input is exhausted, and the echo, counters, scratch and accumulator are empty |
| `pack_full_reject` | for **any** `bs` with `rawQuery bs = none`: `reject` within `4 · |bs| + 7` transitions. This covers odd bits, truncation inside any field, a missing field, malformed tags or numbers, and bits left over after a complete query |
| `specAll_rawQuery` | the converse direction: a complete read is exactly a string `rawQuery` accepts, and it denotes the query `rawQuery` returns |
| `pack_full_rawFrame` | **under `rawFrame`'s validity premise**: the frame `rawFrame` packs is `frameOf (recsAll q) trailer`, the regions the machine wrote, and `frameOf_recsAll` identifies that with `Store.queryFrame` |

**Syntax is not validity.** `pack_full_run` has no validity premise, and the machine checks none.
A syntactically complete query that fails `Checker.valid` still reaches `ok` with its regions
as read. `rawFrame` refuses it, so no frame equation is claimed without `valid q = true`. The
kernel regression runs both cases.

| input | result |
| --- | --- |
| a valid query with finals `[inr 0, inl 1]`, queried state `inl 1`, word `[1, 0, 1]` (140 raw bits) | `ok` at exactly **293** = `fullCost`; all nine record stacks equal `recsAll` (scratch and accumulator empty), input and echo empty; finals, root and word spelled out; `rawFrame bF trailer = some (frameOf (recsAll qF) trailer)` |
| the invalid `qE` (complete syntax) | `ok`, regions as read; `rawFrame` is `none` |
| cut at 103 (inside the finals), 116 (queried state missing), 117 (odd, inside it), 122 (word missing), 128 (inside the word) | `reject` at 223, 251, 252, 261, 267 |
| one bit short / one token short | `reject` at 281 / 280 |
| trailing `s` token, trailing extra count field, trailing odd bit | everything read, then `reject` at 293 by the complete-input check |
| empty input | `reject` at 1 |

## The normalization (sixth tranche)

Between syntax success (`ok`) and the assembly, the packer deduplicates repeated declarations
**on the machine**, following #8940's spec. The declaration records are deduplicated keeping
first occurrences. Each edge's obligation records are deduplicated the same way, which on a valid
query is `canon (declDedup states)` of the old list (`Normalize.canon_declDedup`), and the edge's
count is rewritten.

| label | what it does |
| --- | --- |
| `dh m` | takes the next record of the declarations (`m = decl`) or of one edge's obligations (`m = tgt`) |
| `drd` | reads its index onto the key counter, its tag into the label |
| `dsc`, `dsc1`, `dsu`, `dkr` | scans every kept record: its index counted down against the key, its tag compared in the label, the key restored |
| `dre` | puts the scanned records back (`xfer_full`) |
| `dap`, `dau` | drops the record if a copy was found, otherwise appends it, plus one tick of the obligation count |
| `eh`, `ec1`, `ec2`, `ecn` | copies an edge's source and letter, drops its old count |
| `efin`, `ef1`, `ef2` | writes the new count, then the kept obligations in order |
| `efinal`, `asm0` | lays the edge records back in order and starts the assembly |

The theorems:
- `dedup_step` and `dedup_loop`: one record, and the whole list, as `List.foldl` of
  first-occurrence deduplication.
- `edge_norm_step` and `edge_loop`: one edge, and all of them.
- `norm_run`: from `ok` to the assembly with `recsAll (normStream q)`, within `normBound`.
- `normStream_eq_normQuery`: `normStream q = Normalize.normQuery q` on a valid query.
- `pack_assemble`: from raw bits to the handoff, with the normalized `queryFrame`.
- `pack_assemble_le`: at most `50 · (|bs| + 1)^3` transitions.

The kernel regression is a valid query declaring `inr 0` twice, with an edge whose canonical
obligation list repeats it. Its frame is exactly `Normalize.normQuery`'s, not the original.

## Physical assembly (fifth tranche)

`ok` is reached only after the complete-input check succeeds, so a rejecting run never reaches
the assembly. From `ok`, the assembly builds `frameOf (recsAll q) trailer` on the record stack
`frame`; `frameOf_recsAll` shows this is `Store.queryFrame`. The frame is built from the bottom
up:

| label | what it does |
| --- | --- |
| `ok` | pushes the first `ssep` above the trailer |
| `.a1 d` | `xfer_run`: region `d` reversed onto `tmp` |
| `.a2 d` | `xfer_run`: `tmp` reversed again onto the frame, so region `d` keeps its order; then `asmNext d` pushes the marks `frameOf` puts above it and starts the next region |
| `hand` | **the handoff**: the frame is assembled and every other stack is empty; it halts in `accept` |

The regions go in the order `fin`, `root`, `word`, `letr`, `rule`, `edge`, `decl`. The marks are
`ssep` above `fin`, `zmark ssep` above `root`, `vmark ssep` above `word`, and `ssep` above
`letr`, `rule` and `edge`. `asmState R F m` names the configuration after any prefix of the
moves, and `move_run` is one region.

| theorem | statement |
| --- | --- |
| `asm_run` | for any regions of `Plain` symbols: exactly `asmCost R` transitions from `ok` to `hand`, with `frameOf R F` on the frame stack |
| `assemble_run` | for a query's regions and any trailer already on the frame stack: `hand`, with `queryFrame … trailer` on the frame stack and **every other stack empty** (`handE`) |
| `pack_assemble`, `packer_assemble` | for **any** raw `bs` with `rawQuery bs = some q`: one run of at most `assembleBound q` transitions from the initial configuration (or `Turing.initList packer bs`) through the normalization to the handoff, with the normalized frame |
| `pack_assemble_accept` | one more transition halts in `accept` with the frame in place |
| `pack_assemble_le` | **uniformly polynomial in `bs.length`**: at most `50 · (|bs| + 1)^3` transitions, the normalization's scans dominating, and `2 · |frame| ≤ |bs| + 12` (the seven regions hold three fewer symbols than the encoding has tokens, `regionSum_le`) |
| `pack_full_reject` | unchanged: whenever `rawQuery bs = none`, `reject` within `4 · |bs| + 7`, before any assembly |

There is still no validity premise. A syntactically complete invalid query is assembled too, as
the `queryFrame` of its fields as read.

| input | result |
| --- | --- |
| the valid 140-bit query (two edges, a rule with replacement words, two finals, a three-letter stack word) | `hand` at **549** (bound `assembleBound = 2112`); the frame stack equals `queryFrame` symbol for symbol (76 symbols, spelled out) and equals `rawFrame`'s frame; every other stack is empty |
| the invalid `qE` | `hand`, its frame is `queryFrame` of the fields as read; `rawFrame` refuses it |
| trailing bits / a cut inside the word | `reject` at 293 / 267, frame stack empty |

### Handing the frame to `wProgram`

This is done in [the raw solver](pds-raw-solver.md). A separate module retargets the packer's
`hand` to `wProgram`'s entry. The packer's `frame` stack is `wProgram`'s `cand` stack there, so
the frame is never copied.

## Not claimed

Every region is packed and assembled into `queryFrame` on one stack, and the run ends at the
handoff. No `Checker.valid` check runs inside the packer itself, and it makes no reachability or
complexity claim. The validator in front of it and `wProgram` after it are joined in
[the raw solver](pds-raw-solver.md).
