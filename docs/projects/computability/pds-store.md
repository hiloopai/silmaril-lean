# A mutable work store: the saturation table on a machine

[The validator](pds-validator.md) decides `Checker.valid` and hands its successor the encoding
intact. Every pass in it **reads**. Saturation does not read — it *accumulates*, and the table it
accumulates is exponentially large in the input. This topic is the store that holds it, as a real
`Turing.FinTM2`, with a verified lookup, a verified append-if-absent, a loop that runs the append
once per candidate, and a simulation theorem against
[`Saturation`](../../../Silmaril/Computability/Pds/Saturation/Defs.lean)'s set model.

## The representation

A **record** is a token string: for the table, `Encode.encEdge e`, the encoding of one automaton
edge — the same encoding the checker and the validator already use. The store is a stack of
records, each terminated by a separator:

```lean
inductive WSym | sep | tok (t : Tok)

recSyms   r  = r.map .tok ++ [.sep]          -- one record
storeSyms rs = rs.flatMap recSyms            -- the store
keySyms   r  = r.map .tok                    -- the key: no terminator, so running out ends it
edgeStore es = storeSyms (es.map encEdge)    -- the table, as edges
```

**Nothing is a unary tally.** An edge's encoding is its source, its letter and its obligation
list, each a unary index *below the state count*, so a record is polynomial in the query; what a
saturation grows is the **number** of records, so the store's length is what goes exponential,
never the height of a counter. Six stacks (`key`, `kbk`, `str`, `sbk`, `cand`, `cbk`), fifteen
labels, and a twenty-four-value state register.

The one design fact that makes this cheap: a `TM2.Stmt` is a whole statement tree executed in
**one** label-to-light transition, so a single transition can pop one stack, compare its symbol
with one popped from another, and push onto two more. Comparing two stacks' heads is one
transition, not a protocol.

## The reusable layer

Five statement shapes, each proved once and instantiated at several labels — this is what a
later operation reuses instead of a new traversal template:

| shape | what it does | cost |
| --- | --- | --- |
| `xfer src dst self cont upd` | move a stack onto another, reversing it | `|src| + 1` |
| `xfer2 src d₁ d₂ …` | the same onto **two** stacks — how a record is appended while the key is kept | `|src| + 1` |
| `drain src self cont` | drop a stack | `|src| + 1` |
| `scanRec src dst …` | move one separator-terminated record | `|record| + 1` |
| `cmp`/`srd`/`kend`/`skip` | the lockstep comparison of the key against one record | 2 per symbol pair |

`xfer_run`, `xfer2_run`, `drain_run` are stated over an **arbitrary** stack function
`s : WStk → List WSym` with `Function.update` describing the result, so they frame over whatever
else a machine keeps — which is the part that usually breaks when an operation is embedded in a
bigger machine.

## The operations

```lean
find_run   : key's membership in the state's `hit`, store and key back exactly as they were
insert_run : the store afterwards is `storeSyms (insertRec r rs)` — the table changed
union_run  : one insert per candidate record, each reading the table the last one left
```

The calling convention is: key on `key`, table on `str`, the three backup stacks empty — and
every operation leaves them empty again, which is what lets them compose. The bounds are
polynomials in **the storage the operation is handed**, not in the input length (the store is not
a function of the input length, which is the whole point):

```
recCost    nr nk = 3 * nr + 3 * nk + 5                       -- one record, compared and put back
findBound  S K N = 4 * S + N * (3 * K + 5) + K + 4           -- S store symbols, N records, key K
insertBound      = findBound + (2 * K + 4)                   -- the separator and the key, twice
stepBound        = insertBound + (3 * W + 4)                 -- one loop iteration, records ≤ W
unionBound W N M = M * stepBound ((N + M) * (W + 1)) W (N + M) + (W + 3)
```

## On edges, and the simulation

`encEdge` is injective (it decodes: `Encode.decEdge_encEdge`), so the machine's record operations
**are** edge operations, and the loop's table is the saturation round's edge set:

```lean
find_edge   : hit = decide (e ∈ es)
insert_edge : the store denotes `insertEdge e es`
union_edges : the store denotes `insertAll cs es`

insertAll_mem      : x ∈ insertAll cs es ↔ x ∈ cs ∨ x ∈ es
insertAll_nodup    : es.Nodup → (insertAll cs es).Nodup
insertAll_satStep  : x ∈ insertAll (satCandidates states sys A) A.edges ↔ x ∈ (satStep states sys A).edges
satStep_run        : the machine run, the table it halts with, and that equivalence together
insertAll_unionC   : x ∈ insertAll cs es ↔ x ∈ (Cost.unionC cmp es cs).value
```

`satStep_run` is the simulation theorem: run the loop with the round's candidates on the
candidate stack and the automaton's edges as the table, and the table the machine halts with
denotes exactly `Saturation.satStep`'s edges, duplicate-free, within `unionBound` transitions.
Membership is the right level: the model's `Automaton.Accepts` depends on the edge list only
through membership, and the loop's list order is the reverse of `List.union`'s. `insertAll_unionC`
is the same statement against [the charged cost model](pds-charged-cost.md): the operation the
cost model pays for is the one the machine performs.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Store/Examples.lean) runs the real `Turing.TM2`
step function in the kernel on the records a round **actually derives** —
`satCandidates states sys A₀` for a two-rule system, encoded with `encEdge`:

| run | transitions | result |
| --- | --- | --- |
| lookup of a record that is there (one-record table) | 25 | `hit`, key and table intact |
| lookup in an empty table | 5 | miss, intact |
| lookup against two records, neither the key | 58 | miss, both restored |
| the round's two candidates into an empty table | 122 | the table is `insertAll`'s, 16 symbols |
| the candidate list `[e, e]` | 84 | **one** record (6 symbols) |
| a candidate already in the table | 47 | table untouched |

`[e, e]` is the case the store exists for: the second iteration looks the record up in the table
the first iteration appended it to, finds it, and appends nothing. The bounds hold with room —
`findBound = 53` against 25 actual, `unionBound 12 1 2 = 741` against 122 — and the table is
`satStep`'s edge set member for member while **differing from it as a list**, which the examples
also check.

## Generating a round's candidates from a frozen table

The expensive half of a saturation round is **reading the table**, and the table is the thing
that goes exponential. The generation scan reads it once, left to right:

| phase | what it does | cost |
| --- | --- | --- |
| `gcmp`/`gsrd` | match the record's **head** — its source and letter — against the key | 2 per head symbol, stopping at the first mismatch |
| `gend` | the head matched: move the record aside while **copying its tail** | 1 per symbol |
| `gsep`/`gtail`/`ghead`/`gnpr` | write the generated record: separator, tail, then the **new head**, which is kept for the next match | 1 per symbol |
| `gskip` | the head did not match: move the record aside | 1 per symbol |
| `gnext` | put the head back and take the next record | 1 per head symbol |

```
genStep  W K P   = 3 * W + 3 * K + 3 * P + 8
genBound W K P N = N * genStep W K P + (K + 1) + (N * (W + 1) + 1) + 3
roundBound W K P N = genBound W K P N + genMoveBound W P N + unionBound (W + P) N N
```

**No product, no subset enumeration.** One pass over the table, at most one generated record per
stored record, each of length at most `W + P` — so the intermediate output and the work are both
*linear in the table the scan was handed*. A table that is singly exponential in the original bit
length gives a singly exponential round; nothing here multiplies two exponential quantities, and
the machine's work is its transitions, not a Lean computation.

The table is **frozen** while the candidates are produced: every record the scan passes is moved
to a backup stack and put back, so `gen_run`'s conclusion has the store it started with, symbol
for symbol, and the generated records on a stack of their own.

### Why a prefix match is the round's own subroutine

An edge record is `encState source ++ encNat letter ++ encListWith encState targets`, so its
**head** is exactly its source and letter, and the head's two fields decode
(`edgeHead_prefix`). Matching a head is therefore deciding `e.source = q ∧ e.letter = γ` — which
is `Obligation.edgesFrom`, the charged core's `edgesFromC` (`Cost.edgesFromC_value_edges`) — and
dropping it leaves the obligation list's encoding untouched, so writing a new head builds the
record of the edge with a new source and letter and the **same** obligations:

```lean
genRecs_edges : genRecs (edgeHead q γ) (edgeHead (.inl src) pop) (es.map encEdge)
                  = (genEdges q γ src pop es).map encEdge
genEdges q γ src pop es = (es.filter fun e => e.source == q && e.letter == γ).map
                            fun e => ⟨.inl src, pop, e.targets⟩
```

That is `satCandidates` itself for a rule with **one target whose replacement word is one
letter**, because the lead sets of a one-letter word are the obligation lists of the edges that
read it, and on a table of canonical obligation lists — which [the validator](pds-validator.md)
decides — the canonicalization is the identity:

```lean
leadSets_single : leadSets A q [γ] = (Obligation.edgesFrom A q γ).map Edge.targets
satCandidates_single :
  satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A
    = (Obligation.edgesFrom A (.inl loc) γ).map fun e => ⟨.inl src, pop, canon states e.targets⟩
genEdges_satCandidates (hcanon : ∀ e ∈ A.edges, e.targets = canon states e.targets) :
  genEdges (.inl loc) γ src pop A.edges = satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A
```

### One round, end to end

```lean
round_edges (hcanon …) (hW …) (hK …) (hP …) :
  ∃ j w' es, j ≤ roundBound … ∧
    RunsTo wProgram j
      (wcfg .gcmp wStart ⟨head on the key, the table on the store, the new head on npre⟩)
      (wcfg .over w' (wsk [] [] (edgeStore es) [] [] [])) ∧
    (∀ x, x ∈ es ↔ x ∈ (satStep states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A).edges)
```

Generation, the handover (the records are moved twice so their symbols keep their order, and the
new head is dropped), and then the candidate loop of the previous slice: the table the machine
halts with has exactly `Saturation.satStep`'s members, with duplicates suppressed by `insert`.

### Computed

| run | transitions | result |
| --- | --- | --- |
| generation, four records, two matching | 154 | two candidates (27 symbols), table and head intact |
| the dead case: a head no record carries | 97 | nothing generated, table intact |
| the empty table | 5 | nothing generated |
| the whole round on those four records | 709 | six records: the four it had and the two it derived |
| a round whose candidate is already stored | 264 | the table grows by **nothing** |
| the dead round, and the empty round | 123, 23 | the table unchanged, and empty |

The two matching records are the interesting case: they have the **same** source and letter and
different obligations, which is the nondeterminism a lead set has — the machine emits both. The
records that differ in their source or their letter are passed over and restored. `genBound` is
381 against 154 actual and `roundBound` 5880 against 709, and the examples check that the
generated list **is** `satCandidates` and that the final table is `satStep`'s, member for member.

## The canonical join of two stores of alternatives

The step both of the remaining recursions are built from — a rule's targets
(`Obligation.joinAll`) and a suffix layer's expansion — is the same one: the **canonical union
of every pair of alternatives, deduplicated into an accumulator**. This is that step, as a
binary operation on two serialized stores.

### Alternatives are fixed-width masks

A canonical obligation set is `states.filter (· ∈ T)`: it keeps the declared states that occur
in `T`, duplicate declarations included. So it is exactly **one bit per declaration**, and:

| set operation | mask operation |
| --- | --- |
| union, canonicalized | **bitwise or**, one lockstep pass |
| canonicalization | free — a mask is canonical by construction |
| duplicate detection | record equality, which `insert` already decides |

```lean
orMask_maskFor : orMask (maskFor states T) (maskFor states U) = maskFor states (T ++ U)
maskOf_maskFor : maskOf states (maskFor states T) = canon states T
```

A mask is a record of `states.length` tokens, so it is a record like any other: the candidate
loop of the earlier slice deduplicates masks with no new machinery.

### The machine

Ten labels and **no new stacks** — the join runs on the ones the lookup and the generation scan
leave free:

| stack | role in the join |
| --- | --- |
| `out` | the first store's alternatives, consumed |
| `npre`/`pbk` | the second store's alternatives, and its backup — restored after every outer pass |
| `key`/`kbk` | the alternative in hand, and its backup — restored after every pair |
| `obk` | the union being built |
| `cand` | the pairs, one record each |
| `str` | the accumulator, untouched until the candidate loop runs |

Two transitions a bit (`ji0` reads the second store's bit and backs it up; `ji1` reads the bit in
hand, backs it up, and pushes their or), then the record is written and both operands restored.
Every scratch stack comes back empty, which is what lets the candidate loop take over.

```
pairCost  W        = 4 * W + 5
innerCost W NB     = NB * (pairCost W + (W + 1)) + (3 * W + 6)
joinBound W NA NB  = NA * (innerCost W NB + (2 * W + 4)) + (NB * (W + 1) + 2)
joinStepBound W NA NB NACC = joinBound W NA NB + unionBound W NACC (NA * NB)
```

Polynomial in the two stores' sizes and the declaration count. The enumeration is over **pairs
of alternatives**, never over subsets of a stored table.

### Against the set model, and the cap

```lean
joinStep_masks : T ∈ Obligation.joinStep states accSets optSets ↔
  ∃ m ∈ joinPairs (accSets.map (maskFor states)) (optSets.map (maskFor states)),
    T = maskOf states m

joinStep_machine states accSets optSets :
  ∃ j w' res, j ≤ joinStepBound … ∧ RunsTo wProgram j (the join's entry) (the halt) ∧
    (∀ T, T ∈ Obligation.joinStep states accSets optSets
            ↔ ∃ r ∈ res, T = maskOf states (toMask r)) ∧
    res.Nodup ∧ res.length ≤ 2 ^ states.length

join_length_le_two_pow (hnodup : l.Nodup) (hmask : ∀ r ∈ l, ∃ T, r = maskToks (maskFor states T)) :
  l.length ≤ 2 ^ states.length
```

The cap is the point of deduplicating **at each step**: a deduplicated store of masks denotes a
deduplicated list of canonical sets, so `Obligation.length_le_two_pow` applies to it. However
many pairs a step enumerates — at most `NA * NB` records, each `states.length + 1` symbols —
what the fold carries to its next step is at most `2 ^ states.length` records. Nothing
multiplies across the fold, which is exactly the invariant the charged model relies on.

### Computed

| run | transitions | result |
| --- | --- | --- |
| `{r₀, r₁} ∪ {r₀}` — **overlap** | 70 | one record |
| `{r₀} ∪ {r₁}` — disjoint | 70 | one record |
| two pairs with the **same** union — duplicate outputs | 134 | **one** record |
| no alternatives on the second store | 19 | nothing |
| the single **empty** obligation set (`joinStart`) | 147 | the first store back, two records |
| no alternatives on the first store | 9 | nothing |

Every run ends with **every** scratch stack empty, which the examples check alongside the
accumulator, and each result is compared against `Obligation.joinStep` of the same inputs.
`joinBound 3 2 1 = 98` and `joinStepBound 3 2 1 0 = 284` against 134 actual.

## The fold: `Obligation.joinAll`, as one machine loop

The binary step above, **repeated by the machine**: one loop, not one `FinTM2` run per operand
replayed from Lean. The accumulator the machine halts a step with is the accumulator the next
step reads.

### The sequence is framed on the candidate stack

The unconsumed operands ride **below** the candidates, on the stack every operation already
frames:

```
seqSyms stores = stores.flatMap fun st => storeSyms st ++ [ssep]
```

One store separator per store, so an **empty store is one separator** — which is how "no
choices" is told from "one choice, the empty obligation set". Two consequences worth stating:

* Nothing else had to be re-framed. Every earlier statement pins the other stacks to `[]`; a
  new stack would have forced all of them to be re-proved. Instead the candidate loop's stop is
  now a parameter, `StopMark tl after` — either the end of the stack (`nil`) or a separator it
  consumes (`mark`) — and `union_run` holds for both.
* The loop head is the candidate loop's **own exit**, `.over`. It pops the candidate stack: if
  the sequence is spent it halts; otherwise it pushes the symbol back and runs an iteration.

| label | one iteration |
| --- | --- |
| `.over` | the loop head: halt on the actual end of the sequence, else continue |
| `.f1`/`.f2` | the accumulator moved `str → cbk → out`, into the join's first operand |
| `.f3` | the next option store taken off the sequence, its separator consumed |
| `.f3b` | a separator pushed back, so the candidate loop knows where to stop |
| `.f4` | the store moved into the join's second operand, falling into `jo1` |

```
foldStepBound W NB  = joinStepBound W (2 ^ W) NB 0
                        + 2 * (2 ^ W * (W + 1)) + 2 * (NB * (W + 1)) + 6
joinAllBound W NB M = M * foldStepBound W NB + 1
```

One iteration per store, charged at the largest the accumulator can be — which canonicality
caps at `2 ^ W` — plus the loop head's last look.

### Against `Obligation.joinAll`

```lean
joinAll_machine states NB optStores (hm : every supplied mask is a `maskFor`)
    (hNB : every supplied store has at most NB alternatives) :
  ∃ j w' res, j ≤ joinAllBound states.length NB optStores.length ∧
    RunsTo wProgram j
      (.over, the singleton zero mask on `str`, the framed sequence on `cand`)
      (halted, res's records on `str`, every other stack empty) ∧
    (∀ T, T ∈ Obligation.joinAll states id
            (optStores.map (fun ms => ms.map (maskOf states))) (Obligation.joinStart states)
          ↔ ∃ m ∈ res, T = maskOf states m) ∧
    res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧ res.length ≤ 2 ^ states.length
```

The induction is `fold_run`, which carries the invariant a step at a time: the accumulator
denotes the Lean fold's accumulator, is duplicate-free, and is still a list of canonical masks —
so `maskList_length_le_two_pow` caps it **at every step**, not only at the end. The step's own
membership is `joinStep_masks_gen`, stated for arbitrary mask lists because a fold's accumulator
is whatever the last step left; it rests on `canon_append_canon` (canonicalizing the operands
first changes nothing).

Peak serialized work, per iteration (`foldStep_work_le`): the accumulator at most
`2 ^ W * (W + 1)` symbols, the option store at most `NB * (W + 1)`, the pairs it enumerates at
most `2 ^ W * NB * (W + 1)`. The pairs are transient; what the next iteration reads is the
deduplicated accumulator. And `joinAllBound_cap` says that when the supplied stores themselves
obey the cap — as a previous fold's or layer's output does — the whole fold's charge is single
exponential in the declaration count, per store.

### Computed

| fold | transitions | result |
| --- | --- | --- |
| **three stores**, a repeated alternative, overlap, an empty obligation set among the choices | 1065 | **three** alternatives out of twelve enumerated pairs |
| a **zero-operand** fold | 1 | the singleton zero mask — `joinStart`, not "no choices" |
| **empty choices mid-fold** (`[{r₀}, ∅, {r₁}]`) | 146 | nothing, and the rest of the sequence still read |
| **duplicate declarations** in the state list | 330 | `canon`'s own list, duplicates included |

Each result is compared against `Obligation.joinAll` of the same inputs — record for record, as
it happens — and every run ends with every scratch stack empty. `joinAllBound 3 2 3 = 26395`
against 1065 actual; the three-store result serializes to 12 symbols against the capped
`2 ^ 3 * (3 + 1) = 32`.

## A frozen keyed layer, gathered into the fold

The fold's operands stop being supplied: they are **read out of a frozen layer by the machine**,
selected by an obligation mask. Gather and fold are one program — `.sl0` through `.sl5`, then
the fold's loop head, then the halt — and no option sequence is computed outside it.

### The layer is positional, and the key is a position

A layer assigns each **declared state** its canonical obligation sets. Serialized, that is one
option store per declaration, in declaration order:

```
layerSyms stores  = seqSyms (stores.map fun ms => ms.map maskToks)
layerStores states tab = states.map fun q => (tableLookup tab q).map (maskFor states)
```

The same framing the fold consumes, so a gathered selection is a **fragment of the layer** and
nothing is re-encoded. Three proved facts make a position an honest key:

| | |
| --- | --- |
| `tableLookup_map` | a table over the declaration list answers each declared state with its own entry, **however often that state is declared** — an entry is a function of its key, so two positions declaring the same state hold the same store |
| `tableLookup_not_mem` | **off the declared domain** there is no position, and `Obligation.tableLookup` answers `[]`: the empty store, which is "no choices" |
| `selectStores_map` | the positions a mask selects are exactly the declarations it denotes |

A **present state with no alternatives** is the empty store — one separator. A state whose
single choice is the **empty obligation set** is a store with one all-clear mask record. Those
are different serializations, and the examples run both (91 transitions against 127).

### The gather

The obligation mask is on `key`, the layer on `cand`:

| label | one pass |
| --- | --- |
| `.sl0` | start the accumulator's record — the separator it ends with |
| `.sl1` | read the next mask bit, and add a **clear** bit to the accumulator: the fold's starting mask is written to the mask's own width |
| `.sl2` | move the layer's next store to the backup, **copying it to the output in the same transition** when its bit was set |
| `.sl3` | the mask spent: put the layer back, symbol for symbol |
| `.sl4` | push the **sequence marker** (`esep`), so the fold stops above the layer |
| `.sl5` | lay the gathered stores on top of it, and fall into the fold's loop head |

Both the backup and the output are reversed by construction, which is exactly what puts the
layer back unchanged and the gathered sequence in declaration order. The fold's loop head now
halts on `esep` too (`SeqEnd`: the end of the stack, or a marker it consumes), so **the layer
survives the fold** and the next edge can be gathered from it.

```
gatherBound S W       = 3 * S + W + 5
gatherJoinBound W NB M S = gatherBound S W + joinAllBound W NB M
```

Linear in the serialized layer and the mask's width, plus the fold.

### Against `Obligation`'s own suffix layer

```lean
gatherJoin_machine states tab NB bits … :
  ∃ j w' res, j ≤ gatherJoinBound … ∧
    RunsTo wProgram j (.sl0, the mask on `key`, the layer on `cand`)
      (halted, res on `str`, **the layer back on `cand`**) ∧
    (∀ T, T ∈ Obligation.joinAll states (Obligation.tableLookup tab) (maskOf states bits)
            (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
    res.Nodup ∧ res.length ≤ 2 ^ states.length

edge_targets_machine … (hcan : targets = canon states targets) :
  … ↔ T ∈ Obligation.joinAll states (tableLookup tab) targets (joinStart states) …

layer_entry_eq (hq : q ∈ states) :
  tableLookup (Obligation.layer states A tab γ) q
    = ((edgesFrom A q γ).flatMap fun e =>
        joinAll states (tableLookup tab) e.targets (joinStart states)).dedup
```

`Obligation.layer`'s entry for a state **is** the deduplicated union, over its edges, of exactly
the fold the machine runs — so `layer_entry_mem` places one edge's machine output in the layer
entry it belongs to. What is still missing for a full layer is the iteration: one gather per
edge, the per-state union of those, and the assembly of the next layer. The window this lands is
stable: entry `.sl0` with a mask and a layer, exit halted with the layer intact, so the driver
can run it per edge without re-serializing anything.

Storage, under the canonical caps: `layerStores_length_le` bounds the serialized layer by
`|states| * (NB * (|states| + 1) + 1)`, and `gatherJoinBound_cap` turns `NB ≤ 2 ^ W` into a
charge single-exponential in the declaration count — the fold runs at most `W` iterations,
because a mask cannot select more stores than it has bits.

### Computed

| run | transitions | result |
| --- | --- | --- |
| **two obligations** off a tagged, permuted layer — a nontrivial join | 318 | two alternatives out of four pairs, the layer back symbol for symbol |
| **three obligations**, same layer | 401 | one alternative |
| **zero obligations** (all-clear mask) | 47 | the singleton zero mask — `joinStart` |
| a declared state with **no alternatives** among the selection | 91 | nothing: an empty choice collapses the fold |
| a state whose single choice is the **empty obligation set** | 127 | what the fold had — the distinction the serialization keeps |
| **duplicate declarations** in the declaration list | — | both positions hold the same store |

Every run is compared against
`Obligation.joinAll states (Obligation.tableLookup tab) … (Obligation.joinStart states)`, and
every run ends with the layer restored and every scratch stack empty.
`gatherJoinBound 3 2 3 19 = 26460` against 318 actual.

## A whole suffix-layer entry, as one machine run

The last operand supplied by hand goes too. A declared state's **entry** in the next layer is,
by `Obligation.layer`'s own definition, the deduplicated union over its outgoing edges of each
edge's gathered-and-folded obligations — and that is one run of this machine over a frozen
layer, which it leaves exactly as it found it.

### The index is `edgesFrom`

```lean
edgeMasks states A q γ = (Obligation.edgesFrom A q γ).map fun e => maskFor states e.targets
```

One fixed-width mask per outgoing edge, **by definition** the canonical target sets
`Obligation.edgesFrom` gives. That is an index, not a precomputed join: the machine still looks
every target up in the layer, joins the alternatives and deduplicates them.

How it will be built at runtime, from the frozen saturation edge table: the generation scan
(#7555) already finds exactly the records whose head is a given source and letter —
`edgeHead_prefix` **is** `edgesFrom` — and copies each match's tail, which is the edge's
obligation list. Turning such a tail into a fixed-width mask is one pass per declaration over
that tail, deciding membership with the lookup the store already performs. **That pass is not
built here**, so the masks are supplied; everything downstream of them is not.

### The loop

| phase | labels | what it does |
| --- | --- | --- |
| prepare | `q0`–`q10` | park the layer, take the next edge mask off the framed store of them, put the accumulator into the frame the gather rides above |
| gather and fold | `sl0`–`sl5`, the fold, the join | the gather and the fold of the two previous slices, ending at the **continuation mark** |
| merge | `m1`–`m10` | rebuild the frame the next iteration reads, and put the accumulator on top as the candidates |
| deduplicate | `loop`–`over` | the candidate loop folds the fold's output and the accumulator together, suppressing duplicates |
| close | `x1`, `x2` | the masks spent: the layer goes back, and the machine halts with the entry on the store stack |

Two stack facts shape this. The gather needs the layer on top of the candidate stack; the
candidate loop needs *its* candidates there — so each iteration rotates the frame once, which is
what the `q` and `m` phases are. And the candidate loop's own frame pins every other stack to
empty, so the layer, the masks still to read and the accumulator all ride **below** the
candidates, where the loop's `StopMark` already leaves them untouched.

`.over` now reads which mark ended a sequence: `esep` halts (the standalone runs of the two
previous slices, unchanged), `kmark` goes to the merge phase, `qmark` goes back to the loop head.
Which mark a gather writes rides in the state's comparison flag (`markOf`), which the gather
preserves — so there is still **one** gather, serving both the standalone run and the loop.

```
entryStepBound W NB SL SM SA = gatherJoinBound W NB W SL + unionBound W (2^W) (2^W)
                                 + 4*SL + 4*SM + 4*SA + 2*(W+1) + 24
entryBound W NB SL K = K * entryStepBound W NB SL (K*(W+1)) (2^W*(W+1)) + (2*SL + 6)
```

Linear in the serialized layer, the masks and the accumulator, once per edge — and the
accumulator is charged at the cap, because canonicality holds it at `2 ^ W` masks at **every**
step, not just at the end.

### Against `Obligation.layer`

```lean
entry_run … (hden : ∀ T, T ∈ D ↔ ∃ a ∈ ACC, T = maskOf states a) :
  ∃ j w' res, j ≤ … ∧
    RunsTo wProgram j (.q0, the accumulator on `str`, the layer and the masks on `cand`)
      (halted, res on `str`, **the layer back**) ∧
    (∀ T, (∃ x ∈ res, T = maskOf states x)
          ↔ (T ∈ D ∨ ∃ m ∈ masks, T ∈ joinAll states (tableLookup tab) (maskOf states m)
                                      (joinStart states))) ∧
    res.Nodup ∧ res.length ≤ 2 ^ states.length

layer_entry_machine … (hq : q ∈ states) (hcan : the edges' targets are canonical) :
  … ∧ (∀ T, (∃ x ∈ res, T = maskOf states x)
            ↔ T ∈ Obligation.tableLookup (Obligation.layer states A tab γ) q) ∧ …
```

Membership is stated as an **equivalence**, never as list equality: the entry comes out in
whatever order the insertions left it, and that is enough to feed the next layer with no
sorting. Duplicate declarations and off-domain keys are inherited from the gather's keyed
semantics (`tableLookup_map`, `tableLookup_not_mem`) and hold for any declared `q`, including a
state declared twice.

### Computed

| run | transitions | result |
| --- | --- | --- |
| **three edges** out of one state, two with overlapping results, one with no obligations | 1096 | **three** entries out of four results — the overlap deduplicated as it arrived |
| a **dead state's slot**: no outgoing edge reading this letter | 42 | the empty entry, which is `Obligation.layer`'s |

Both runs end with the layer restored symbol for symbol and every scratch stack empty, and the
entry is compared against `Obligation.tableLookup (Obligation.layer …) q` member for member —
the two lists differ in order, which is the point. `entryBound 3 2 19 3 = 92534` against 1096
actual.

## A whole one-letter layer, as one machine run

The per-state loop, driven by the machine over **every** declaration. The frozen previous layer
and a framed sequence of per-declaration mask stores go in; one serialized entry per declaration
— empty slots included — comes out on the store stack, in declaration order. Nothing is
dispatched from Lean: `layer_machine` is a single `RunsTo` from `y0` to the halt.

### The driver

| phase | labels | what it does |
| --- | --- | --- |
| start | `y0` | park the frozen layer the whole assembly reads |
| look | `d5` | another declaration, or the end of the sequence |
| set up | `d6`, `d7` | mark the layer's end, put it back on top, run the per-state loop |
| per state | `q0`…`x1` | that declaration's whole entry, as above |
| emit | `d0`…`d4` | park the masks still to read, emit the entry, put the masks back |
| finish | `z0`, `x2`, `x3` | the layer being built becomes the store; the frozen layer goes back |

Three things make this a real loop rather than a Lean-level repetition:

* **The per-state loop's exit is a continuation.** `x1` reads what follows a declaration's
  masks: the driver's mark `dmark` hands control to `d0`, anything else (or the end of the
  stack) halts. So `entry_run_gen` is proved once, with its exit parameterized, and both the
  standalone entry run and the driver instantiate it.
* **The sequence carries one mark per declaration.** `maskSeqSyms` lays each declaration's store
  down followed by `ssep` then `dmark`, so when the per-state loop consumes that store's
  terminator the mark is exactly what it reads next. A declaration with no outgoing edge is one
  empty slot, and the loop finds its masks spent on the first look.
* **The layer being built rides reversed.** Each finished entry is pushed onto the bottom region
  of the candidate stack, so one pass at the end (`z0`) lays the whole layer on the store stack
  in declaration order — no second traversal, and no re-encoding.

```
layerStepBound W NB SL SQ K = entryBound W NB SL K + 2*SQ + 2^W*(W+1) + SL + 9
layerBound W NB SL SQ K N   = N * layerStepBound W NB SL SQ K
                                + (N * (2^W*(W+1) + 1) + 2*SL + 6)
```

### The input invariant is membership-based, so the output feeds back in

A layer run reads its layer through exactly two predicates:

```lean
LayerOK  states stores NB  : ∀ ms ∈ stores, (∀ b ∈ ms, ∃ T, b = maskFor states T)
                                              ∧ ms.length ≤ NB
LayerDen states stores ent : List.Forall₂
  (fun q ms => ∀ T, T ∈ ent q ↔ ∃ b ∈ ms, T = maskOf states b) states stores
```

`LayerDen` is **pointwise membership** — in any order, with any duplicates in the declaration
list — and nothing in the chain reads the layer as a particular list. The lemma that makes that
sufficient is `joinAll_mem_congr`: a fold's membership depends on its operands only through
*their* membership. And `layer_machine` re-establishes both predicates for its output, with
`2 ^ |states|` as the new bound:

```lean
layer_machine … (hok : LayerOK states stores NB) (hden : LayerDen states stores ent) … :
  ∃ j w' out, j ≤ layerBound … ∧
    RunsTo wProgram j (.y0, layer and mask sequence on `cand`)
      (halted, layerSyms out on `str`, **the frozen layer back**) ∧
    out.length = states.length ∧
    LayerDen states out (fun q => ((edgesFrom A q γ).flatMap fun e =>
      joinAll states ent e.targets (joinStart states)).dedup) ∧
    LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
    (layerSyms out).length ≤ states.length * (2 ^ states.length * (states.length + 1) + 1)

layer_table … : … ∧ LayerDen states out
  (Obligation.tableLookup (Obligation.layer states A tab γ)) ∧ …
```

So the output of one letter is a legal input for the next: that is what the two-letter kernel
run below actually does, with no sorting and no re-encoding in between.

### Computed

| run | transitions | result |
| --- | --- | --- |
| **one letter**, three declarations (three edges, one edge, one dead slot) | 1354 | three slots in declaration order, the dead one empty |
| **the next letter**, reading the first run's **own output** | 656 | the obligation DP's two-letter table, position by position |
| **duplicate declarations**: a state declared twice | 1616 | both positions get the same slot |

Every run ends with the frozen layer restored symbol for symbol and every scratch stack empty.
The one-letter output denotes `[{r₀r₁}, {r₀}, ∅], [{r₁}], []` against `Obligation.layer`'s
`[{r₀}, {r₀r₁}, ∅], [{r₁}], []` — **the same members in a different order**, which is why the
theorem states membership and why the next letter can read it unchanged. Serialized work: the
layer in is 15 symbols, the mask sequence 22, the layer out 19, against the capped
`|states| * (2 ^ |states| * (|states| + 1) + 1) = 99`. `layerBound 3 2 15 22 3 3 = 277767`
against 1354 actual.

## From an encoded edge's obligation tail to a mask

The masks every layer run above reads were supplied. This is the machine writing one, from the
data a saturation round actually holds: the declaration list and an edge's **obligation tail**,
both in `Encode`'s token encoding. No mask is hidden in the input.

### Two passes

| phase | labels | what it does |
| --- | --- | --- |
| split | `s0`–`s2` | drop the tail's unary count, write a record separator after every terminator `s`, and lay the records down as the store a lookup reads |
| write | `c0`–`c8` | one bit per declaration, in declaration order: the declaration goes on the key, the store's **own append-if-absent** answers whether it occurs among the targets, the bit is written, and an absent declaration's appended record is taken straight back off |

The tail is self-delimiting — a state is an `l`/`r` tag, a unary index and the terminator `s` —
so splitting it is one pass with a separator written after each `s`
(`splitToks_states : splitToks (xs.flatMap encState) = stateStore xs`).

The second pass **reuses the lookup** rather than re-implementing it: the lookup's own exit reads
a mark (`bmark`) the writer pushed and comes back to the bit writer instead of entering the
candidate loop. That is why the append has to be undone — the answer is all the writer wanted —
and `bit_run` proves the target store comes back symbol for symbol.

Two semantic points the encoding settles:

* **Tagged indexes are distinct.** `encState_injective` gives
  `encState q ∈ targets.map encState ↔ q ∈ targets`, so a control location and an auxiliary state
  with the same index never answer each other's lookups.
* **Duplicate declarations** are read one position at a time, so they get equal bits.

```
splitBound NT ST         = NT + 2*ST + 4
bitBound ST KQ NT        = insertBound (ST + KQ + 1) KQ (NT + 1) + 4*KQ + 10
maskBound W ST KQ NT     = W * bitBound ST KQ NT + (W + 4)
tailMaskBound W NT ST KQ = splitBound NT ST + maskBound W ST KQ NT
```

Polynomial in the **encoded** sizes: the target count `NT`, the split store's symbols `ST`, the
longest declaration encoding `KQ`, the declaration count `W`. Under this topic's store cap — a
canonical store holds at most `2 ^ W` records, each of a size the stored edge bounds — writing
every mask a round needs stays single exponential in the declaration count; nothing here
multiplies that.

### The exact theorem

```lean
tailMask_machine states targets KQ tl w (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
  ∃ j w', j ≤ tailMaskBound … ∧
    RunsTo wProgram j
      (.s0, the declarations on `cand`, the tail on `npre`)
      (halted, maskSyms (maskFor states targets) ++ [sep] on `out`)
```

`maskFor states targets` is exactly the element `edgeMasks` holds for an edge with those
targets, so this is the producer the layer runs were missing. Handing the record it writes into
a declaration's slot of `maskSeqSyms` is the next step, and is not built here.

### Computed

| run | transitions | mask |
| --- | --- | --- |
| two obligations `{r₀, r₁}` against three declarations | 165 | `[0,1,1]`, which denotes the canonical set back |
| a **tagged collision**: the obligation is the control location `inl 1` | 149 | `[1,0,0]` — the auxiliary state with the *same index* stays clear |
| both of them | 170 | `[1,0,1]` |
| **no obligations** (a unary zero and nothing else) | 112 | `[0,0,0]`, the empty obligation set |
| **duplicate declarations**, obligation `r₀` | 121 | `[1,1,0]` — both positions set |

Every run ends with the mask's record on the output stack and every borrowed stack empty. The
examples also check that `encEdge` is the head the generation scan matches followed by exactly
this tail, that a **matching** head is a prefix and a **non-matching** one is not, and that
dropping the matched head leaves the converter's input. `tailMaskBound 3 2 7 3 = 402` against 165
actual.

## One declaration's slot of edge masks, from the frozen store

The converter writes **one** mask; this drives it over the frozen edge store. The generation scan
matches the complete head `edgeHead q γ` — which **is** `Obligation.edgesFrom`
(`edgeHead_prefix`) — and leaves the matching records' obligation tails; the slot builder then
converts them one at a time and files the masks into one serialized slot.

**No precomputed masks.** The input is the encoded edge store, the declaration records and the
head to match; the output is `storeSyms ((edgeMasks states A q γ).map maskToks)` — the exact
symbols a layer entry run reads for that declaration. It is a single `RunsTo` from the generation
scan's entry to the halt, with nothing dispatched from Lean.

### The phases

| phase | labels | what it does |
| --- | --- | --- |
| match | `gcmp`…`gfstr` | the round's generation scan, with **no new head**, so each match contributes its tail; the table and the key come back |
| frame | `u0`–`u9` | the key dropped, the frozen table and the matched tails laid in a protected frame on the candidate stack, the declaration records back on top, an empty slot marked |
| convert | `t0`–`t8`, then `s0`–`c8` | per tail: the declaration records **duplicated** (the conversion consumes a copy, the frame keeps the original), the tail handed to the splitter, the mask written |
| file | `t9`–`t12` | the splitter's store dropped, the mask filed into the slot |
| close | `e0`–`e6` | the slot becomes the store, the declarations go back above the frozen table |

Two things force this shape. The lookup the mask writer reuses frames **every** stack but the
candidate one, so the unconsumed tails, the frozen table and the slot being built all ride in a
protected frame on `cand` across each conversion — and the declaration records, which a
conversion consumes, are duplicated per tail (`scanStore2`) so the frame keeps the original. And
the generation scan's handover is diverted by a mark (`gmark`) it reads on the candidate stack,
so the scan itself is reused rather than re-implemented.

```
slotStepBound W NT ST SM SS KQ = tailMaskBound W NT SS KQ + 3*SM + 2*ST + 2*(W+2) + SS + 14
slotBound W NT ST SM SS KQ WG N SL STL M K
  = genBound WG K 0 N + 1 + (K + 2*SM + 2*SL + 2*STL + 10)
    + M * slotStepBound W NT ST SM SS KQ + (3*SM + 2*(M*(W+2)) + 9)
```

`genBound WG K 0 N` charges the **whole** table — the records the scan passes over as well as the
ones it matches — and the table is scanned **once**: the per-tail work is linear in the frame,
not in the table. Under this topic's store cap the whole slot stays single exponential in the
declaration count.

### The exact theorem

```lean
slot_machine states A q γ W KQ NT ST SS tl (hK) (hW) (hKQ) (hsz) :
  ∃ j w', j ≤ slotBound … ∧
    RunsTo wProgram j
      (.gcmp, the head on `key`, the frozen store on `str`, the declarations framed under `gmark`)
      (halted, storeSyms ((edgeMasks states A q γ).map maskToks) on `str`,
        the declarations and the frozen store back on `cand`)
```

The slot is the symbol list `layer_entry_machine` consumes, so the handoff is direct: what #7568
read as a supplied `edgeMasks` slot is now produced by this run.

### Computed

| run | transitions | slot |
| --- | --- | --- |
| **three matching edges** out of the control root (one with no obligations) | 1035 | `[0,1,0], [0,1,1], [0,0,0]` |
| the **auxiliary state of the same index** — the edge the first run skipped | 595 | `[0,1,1]` |
| **no matching edge** (a letter no edge reads) | 335 | empty |
| **duplicate declarations** | 974 | both positions set in each mask |

Every run ends with the slot on the store stack, the declaration records and the frozen store
back on the candidate stack, and every borrowed stack empty. `slotBound 3 2 7 11 7 3 20 5 52 24
3 5 = 2232` against 1035 actual.

### A continuation, not only a halt

The same run is also available as a continuation (`slot_cont`): with the driver's mark below the
accumulator, the exit at `.e6` hands control to the per-declaration driver instead of halting.
The mark survives the whole run because the one pass that empties the accumulator stack is a
`scanUntil` — `xfer` that stops at a mark and pushes it back — so a mark at the **bottom** of a
stack outlives the pass that drains the rest of it. Nothing else in the slot run reaches that
bottom, and the transition count is unchanged, so the halting statement above and its kernel
counts still hold.

## The whole one-letter mask sequence, driven over the declaration records

The last Lean-built input goes. The driver is handed the frozen encoded edge store, the
declaration records **twice** — the copy it hands back and the copy its loop reads — and the
encoded letter. Each turn: take the next declaration record off the frame, build that
declaration's head at runtime from the record and a copy of the letter (that is exactly
`edgeHead q γ`, so the matching semantics are the generation scan's unchanged), run the slot
builder with the driver's exit mark, and file the slot the run comes back with.

**No precomputed masks, and no Lean-built list of heads.** The output is
`maskSeqSyms (states.map fun q => edgeMasks states A q γ)` — one slot per declaration, in
declaration order, the **empty slots included**, which is how a declaration that leads nowhere is
told from one that leads to the empty obligation set.

### The frame, and the phases

The frame on the candidate stack, below the declaration records the slot run itself frames:

```
stateStore states ‖ ssep ‖ edgeStore A.edges ‖ esep ‖ stateStore qs ‖ ssep
  ‖ keySyms (encNat γ) ‖ ssep ‖ accumulator (newest first) ‖ esep ‖ rest
```

| phase | labels | what it does |
| --- | --- | --- |
| dismantle | `p0`–`p4` | the declaration records and the table parked, the next record taken (or, none left, finish), the records still to come parked, the letter duplicated — one copy for this head, one for the frame |
| file | `p5`–`p7` | if the slot run left a slot, it goes onto the accumulator with its store mark and the driver's; on the first turn there is nothing to file |
| rebuild | `p8`–`p16` | the frame laid back down innermost part first, the table back on the store stack, the declaration records on top under the slot builder's mark |
| enter | `p17`–`p18` | the head — this record, then the letter — moved onto the key stack, the exit mark written, and the slot run entered at `.gcmp` |
| finish | `r0`–`r9` | the letter dropped, the last slot filed, the accumulator laid on the store stack in **declaration order** by one pass, the table and the declaration records handed back |

The accumulator is newest-first because filing is pushing; the single `scanSeq` pass at `r4`
reverses it, which is why the sequence comes out in declaration order with no sorting anywhere.
Whether a slot is waiting to be filed is read from a mark the slot run's exit leaves — so the
first turn and the later turns share one label chain.

```
seqStepBound W NT ST SM SS KQ WG N SL STL M LT SLM
  = slotBound W NT ST SM SS KQ WG N SL STL M WG + (4*SM + 2*SL + 3*LT + 2*KQ + SLM + 19)
seqFinishBound SM SL LT SLM SQ = 2*SM + 2*SL + 2*LT + SQ + SLM + 14
seqBound … SQ = W * seqStepBound … + seqFinishBound SM SL LT SLM SQ
```

Polynomial in the serialized inputs: `W` slot runs, each charged at the largest head (`WG`) and
the most matching tails (`M`) any declaration has, plus the driver's own passes over the frame.
Under this topic's store cap each slot is single exponential in the declaration count; nothing in
the bound enumerates anything the machine was not handed.

### The exact theorem

```lean
maskSeq_machine states A γ NT ST SS KQ WG STL ME SLM SQ rest w (hW) (hKQ) (hq) (hSQ) :
  ∃ j w', j ≤ seqBound … ∧
    RunsTo wProgram j
      (.p0, the declarations, the frozen store, the declarations again, the letter, an empty
        accumulator — all on `cand`, every other stack empty)
      (halted, maskSeqSyms (states.map fun q => edgeMasks states A q γ) on `str`,
        the declaration records and the frozen store back on `cand`)
```

### Computed

| run | transitions | sequence |
| --- | --- | --- |
| **one declaration** | 967 | one slot of three masks |
| **three declarations**, a **dead slot** in the middle and two **tagged equal indexes** | 2597 | `[[0,1,0],[0,1,1],[0,0,0]]`, `[]`, `[[0,1,1]]` |
| **a letter no edge reads** | 1609 | three empty slots |
| **a repeated declaration** | 2221 | the repeated state's slot twice, both its bits set in the third slot |

Every run ends with the sequence on the store stack, the declaration records and the frozen store
back on the candidate stack, and every borrowed stack empty. `seqBound 3 2 7 11 7 3 20 5 52 24 3
1 12 22 = 8201` against 2597 actual.

### Two exits

The look at `.rx`, where the finished sequence is read, reads the frame. With nothing below the
sequence the machine hands the frozen table and the declaration records back and **halts** — the
standalone producer above. With the producer's exit mark (`lmark`) there, the sequence is handed
to the layer run in the same machine, which is the next section.

## A whole letter, end to end, in one machine

The one-letter dataflow, closed. What goes in on the candidate stack:

```
stateStore states ‖ ssep ‖ edgeStore A.edges ‖ esep ‖ stateStore states ‖ ssep
  ‖ keySyms (encNat γ) ‖ ssep ‖ esep ‖ lmark ‖ layerSyms stores ‖ esep ‖ rest
```

— the declaration records (twice: the copy handed back and the copy the loop reads), the frozen
encoded edge store, the encoded current letter, and the previous serialized layer. **No edge
masks.** What comes out: `layerSyms out` on the store stack, with `LayerOK`, `LayerDen` and the
`Nodup`/cap invariants re-established, and the frame holding the spent layer, a mark, the
declaration records and the frozen edge store — reusable for the pending letters, which ride in
`rest` and are read by no label of either run.

### The transfer, counted

| label | pass | cost |
| --- | --- | --- |
| `rx` | the look that reads what the frame wants done with the sequence | 1 |
| `v0` | the frozen previous layer off the frame | `SP + 1` |
| `v1`–`v3` | the table and the declaration records below the marks | `SL + SM + 3` |
| `v4` | the two sequence marks, and the mark below the spent layer | 1 |
| `v5`–`v6` | the sequence moved `str → obk → cand` — **two** passes, so its order survives | `2 * SQ + 2` |
| `v7`–`v8` | the layer's mark, and the previous layer back on top | `SP + 2` |

```
seqHandoffBound SM SL SP SQ = 2*SP + 2*SQ + SL + SM + 11
letterBound … = W * seqStepBound … + seqFinishBound … + seqHandoffBound SM SL SP SQ
                  + layerBound W NB SP SQ K W
```

The configuration `v8` ends in is exactly `layer_machine`'s entry, so the per-letter semantics
and the canonical caps are the layer run's own — reused, not reproved.

### The exact theorems

```lean
letter_machine states A stores ent γ … rest w (hW) (hKQ) (hq) (hSQ) (hlenS) (hok) (hden) (hcan) (hK) :
  ∃ j w' out, j ≤ letterBound … ∧
    RunsTo wProgram j
      (.p0, the frame above)
      (halted, layerSyms out on `str`,
        layerSyms stores ‖ esep ‖ stateStore states ‖ ssep ‖ edgeStore A.edges ‖ rest on `cand`) ∧
    out.length = states.length ∧
    LayerDen states out (…) ∧ LayerOK states out (2 ^ states.length) ∧ …

letter_table states A tab γ … :
  … ∧ LayerDen states out (Obligation.tableLookup (Obligation.layer states A tab γ)) ∧ …
```

`letter_table` is the same run stated over a table: every declaration's entry has exactly the
members `Obligation.layer` gives it, which is both the denotation and the next letter's input
invariant.

### Computed

| run | transitions | from |
| --- | --- | --- |
| three declarations, the base layer, letter `0` | 4111 | raw encoded edge records |
| the next letter on the **previous run's own output layer** | 2938 | raw encoded edge records |
| a **repeated declaration** | 3898 | raw encoded edge records |
| **no declarations at all** | 139 | raw encoded edge records |

Each ends with the next layer on the store stack, the spent layer and the frozen edge data in the
frame, and every borrowed stack empty; the first is checked against `Obligation.layer` position by
position. The handoff itself is 153 transitions of the first run, and
`letterBound 3 2 8 11 7 3 12 6 57 16 3 1 12 22 15 1 3 = 118621` against 4111 actual — the slack
is the `2 ^ |states|` cap inside `layerBound`.

### Two exits, again

The layer run has its own look now (`x2d`), where the layer it computed is in hand and the frozen
one is still parked: with nothing below the layer in the frame the frozen one goes back and the
machine halts — `layer_machine`, `letter_machine` — and with the **word driver's** mark there, the
next letter is run. Which mark the handoff leaves is itself read from the frame: the producer's
look parks the word driver's mark when the frame carried it, and the handoff's `v4` writes that
mark instead of the plain sequence mark. One transition each way.

## A whole replacement word, as one machine run

The word driver closes the circle. What goes in on the candidate stack, with a **given serialized
base layer** on the store stack:

```
stateStore states ‖ ssep ‖ edgeStore A.edges ‖ esep ‖ letterStore cs ‖ ssep ‖ outer
```

One letter run per letter of the framed word. The layer each run computes becomes the next run's
previous layer; the spent one is **discarded**, so the machine holds one layer at a time, not one
per letter. The declaration records the letter run consumes are duplicated from the copy it hands
back, the next letter is taken off the word, and the frozen edge store and the `outer` frame are
carried through and handed back.

The loop point is the driver's own first label, and the letter run reaches it through two **true
continuations** — the producer's look hands the sequence to the layer run, the layer run's look
hands the layer to the word driver. Nothing is dispatched from Lean, and no intermediate layer is
precomputed or moved from outside.

### The per-letter rebuild

| phase | labels | what it does |
| --- | --- | --- |
| discard | `g0` | the spent layer dropped |
| duplicate | `g1` | the declaration records onto two stacks — the letter run consumes one copy |
| park | `g2`–`g4` | the frozen table aside, the next letter taken, the letters still to come parked |
| rebuild | `g5`–`g12` | the word's marks, the letters still to come, the layer in hand moved into the frame in **two** passes (so its order survives), the handoff mark, this letter |
| hand on | `g13`–`g17` | the records the run consumes, the table, the records handed back — then `.p0` |
| finish | `g18`–`g22` | the word spent: the spare copy dropped, the table and the records back, halt |

```
wordStepBound … = (3*SM + 2*SL + 2*LT + 2*SW + 3*SP + 18) + letterBound …
wordFinishBound SM SL SP = SP + 3*SM + 2*SL + 9
wordBound … LEN = LEN * wordStepBound … + wordFinishBound SM SL SP
```

A letter is charged at the **caps** the driver carries — the widest serialized layer the canonical
cap allows (`SP`) and the longest encoded letter (`LT`) — rather than at the actual sizes, which
is a monotone step down the same bound chain (`letterBound_mono`, and `layerBound_mono_SL` under
it). The only exponential is the `2 ^ |states|` the canonical store cap already carries.

### The order the dynamic program reads

`Obligation.leadTable (γ :: w) = layer (leadTable w) γ`: right to left. The machine consumes the
frame front to back, so the table it ends with is `leadTable` of the **reversed** consumed list
(`leadTable_foldl`), and the framed word is the replacement word **last letter first** — the DP's
own reading order, and the convention a query reader would hand a suffix over in. Turning a
canonically encoded word around on the frame is a record-wise double pass (`moveRec` to a scratch
stack, then `xfer` back, per record); it is **not** built, and `letterStore` names the convention
it would produce.

### The exact theorems

```lean
word_machine states A … cs stores tab outer w … :      -- base-parametric
  ∃ j w' out, j ≤ wordBound … cs.length ∧
    RunsTo wProgram j
      (.g0, layerSyms stores on `str`, the frame above on `cand`)
      (halted, layerSyms out on `str`,
        stateStore states ‖ ssep ‖ edgeStore A.edges ‖ outer on `cand`) ∧
    out.length = states.length ∧
    LayerDen states out (tableLookup (cs.foldl (layer states A) tab)) ∧
    LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧ …

word_leadTable states A … word stores outer w … :      -- the corollary
  … ∧ LayerDen states out (tableLookup (Obligation.leadTable states A word)) ∧ …
```

with the word framed as `letterStore word.reverse` and a base layer denoting
`Obligation.baseTable states`.

### Computed

| run | transitions | result |
| --- | --- | --- |
| the **empty word** | 157 | the base layer, unchanged |
| one letter | 4463 | one layer |
| `[0, 1]` — read `0`, then `1` | 7612 | `[], [{inr 1}], []` |
| `[1, 0]` — the other order | 7208 | `[{inr 0}, {}], [], []` |
| two letters over **duplicate and dead declarations** | 9470 | the repeated state's two positions equal throughout |

The two letters of the test automaton do **not** commute: the machine computes a different layer
in each order, and in a different number of transitions, because the layers it carries have
different sizes. Both are checked against `Obligation.leadTable` of the reversed word, position by
position, and the empty word against `baseTable`.
`wordBound 3 2 8 11 7 3 12 6 57 16 3 1 12 22 99 1 3 5 2 = 251214` against 7612 actual.

## The base layer, built on the machine

The dynamic program's starting table is `Obligation.baseTable`: reading nothing, a declared state
leads to itself. As a layer of masks, declaration `q`'s entry is the single mask with **every**
position holding that same tagged state set — so a repeated declaration has all of its positions
set, not just the one being read, and `inl 1` is never confused with `inr 1`.

The builder writes it from the declaration records alone, with the **same mask writer** the edge
masks use. The writer's return is now parameterized by the mark the frame carries (`tmark` → the
slot builder, `nmark` → the base builder), so nothing of the slot builder is duplicated and the
writer costs the same either way. Per declaration (`b0`–`b15`): duplicate the records — the writer
consumes a copy — read the next declaration and lay it down as a **one-element obligation set**
where the writer reads a tail (its count prefix is two symbols), rebuild the frame, write the
mask, drop the splitter's store and file the mask as one whole store of the layer being built.
When the records are spent (`bz0`–`bz3`): drop the spare copy, hand the records back, and lay the
layer on the store stack in declaration order.

```
baseStepBound W SM KQ = tailMaskBound W 1 (KQ+1) KQ + 5*SM + 3*KQ + W + 18
baseBound W SM KQ = W * (baseStepBound W SM KQ + (W + 2)) + (3*SM + 6)
```

Quadratic in the serialized declarations — one lookup per declaration per declaration — and
`W + 2` serialized symbols a declaration (`baseStores_size`). What it denotes is
`Obligation.baseTable` at every declaration (`baseStores_den`), with the canonical cap
(`baseStores_ok`) and duplicate-freedom (`baseStores_nodup`) the word driver needs.

### Joined to the word driver

The builder's exit **is** the word driver's own first label, so the two compose with no transport
between them:

```lean
baseWord_leadTable states A … word outer w … :
  ∃ j w' out, j ≤ baseBound … + wordBound … ∧
    RunsTo wProgram j
      (.b0, stateStore states ‖ ssep ‖ stateStore states ‖ ssep
              ‖ edgeStore A.edges ‖ esep ‖ letterStore word.reverse ‖ ssep ‖ outer)
      (halted, layerSyms out on `str`,
        stateStore states ‖ ssep ‖ edgeStore A.edges ‖ outer on `cand`) ∧
    LayerDen states out (tableLookup (Obligation.leadTable states A word)) ∧ …
```

Declaration records, frozen encoded edge store, framed word. **No base layer, no edge masks, no
intermediate layer** — and the outer frame comes back untouched.

### Computed

| run | transitions | from |
| --- | --- | --- |
| **no declarations** | 129 | the records alone |
| three declarations, **empty word** | 859 | base formation alone |
| one letter | 5165 | records + edge store + word |
| `[0, 1]` | 8314 | records + edge store + word |
| `[1, 0]` — the other order | 7910 | records + edge store + word |
| **duplicate and dead declarations**, one letter | 4750 | records + edge store + word |

`baseStores dstates = [[1,1,0]], [[1,1,0]], [[0,0,1]]` — the repeated declaration's **both**
positions set — and `baseStores jstates = [[1,0,0]], [[0,1,0]], [[0,0,1]]`, the two index-1 states
kept apart. Both two-letter runs are checked against `Obligation.leadTable` of the reversed frame
order, position by position, and the empty word against `baseTable`. `baseBound 3 11 3 = 1260`
against 859 actual.

## From a canonically encoded word

`Encode` writes a replacement word as `encListWith encNat`: a unary count, then one
self-delimiting unary letter after another (`wordSyms`). The dynamic program reads the word right
to left and the word driver consumes its frame front to back, so the startup turns the **letters**
around while keeping **each letter's own token order** — a unary letter read backwards is a
different letter.

| phase | labels | what it does |
| --- | --- | --- |
| dig | `k0`–`k2` | the declaration records (both copies) and the frozen table parked |
| skip | `k3` | the count prefix dropped — this input is already validated, nothing re-checks it |
| turn | `k4`–`k7` | per letter: the look that finds another, the letter moved aside (its tokens reversed), its terminator written, the letter written back in order above the ones already turned |
| lay | `k8`–`k9` | the turned-around word moved across in **two** passes, so the letters' order survives |
| rebuild | `k10`–`k15` | the table and the records put back — then the base builder's first label |

```
wordPrepBound SM SL LT SW N = 4*SM + 2*SL + N*(2*LT + 3) + N + 2*SW + 13
```

`2 * LT + 3` transitions a letter, the look included; the count costs `N + 1`; the two
order-preserving passes cost `2 * SW + 2`. The trailer below the word is never read.

### The handoff, and what it is for

The word must arrive **framed on its own** — a region terminated by the store mark. That is the
handoff this offers a rule reader: an encoded rule's replacement word, sliced out and framed, is
exactly this input, and `wordPrep_run` is the continuation to call. Slicing it out of an encoded
rule record is *not* part of this pass.

### The exact theorem

```lean
canonWord_leadTable states A … word outer w … :
  ∃ j w' out, j ≤ wordPrepBound … + (baseBound … + wordBound …) ∧
    RunsTo wProgram j
      (.k0, stateStore states ‖ ssep ‖ stateStore states ‖ ssep
              ‖ edgeStore A.edges ‖ esep ‖ wordSyms word ‖ ssep ‖ outer)
      (halted, layerSyms out on `str`,
        stateStore states ‖ ssep ‖ edgeStore A.edges ‖ outer on `cand`) ∧
    out.length = states.length ∧
    LayerDen states out (tableLookup (Obligation.leadTable states A word)) ∧
    LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧ …
```

Every input is encoded data the machine was handed. **No supplied reverse, no base layer, no
masks, no intermediate layer.**

### Computed

| run | transitions | notes |
| --- | --- | --- |
| the **empty word** | 1030 | the count skipped, no letter, the base layer built |
| one letter | 5346 | |
| `[0, 1]` | 8105 | now in the word's **own** order |
| `[1, 0]` | 8509 | the other order: different answer, different cost |
| `[0, 1]` with a **trailer** below the word | 8105 | the *same* count; the trailer comes back symbol for symbol |
| a **nonzero unary letter** over duplicate and dead declarations | 2234 | |

`wordSyms [0,1] = u u s | s | u s` turns into `letterStore [0,1].reverse = u s sep s sep` — the
letters swapped, `encNat 1 = u s` still `u s`. All three nontrivial runs are checked against
`Obligation.leadTable` of the word itself, position by position.
`wordPrepBound 11 57 2 5 2 = 197`.

## One rule's step, from a canonical `encRule` record

A canonical rule record is four unary numbers — the rule's source, the symbol it pops, how many
targets it has, and the first target's location — and then that target's replacement word as
`encListWith encNat`. The word carries **no mark** saying where it ends: its own unary **count**
does, and the slice uses that count as a counter, moving one letter per unit of it. Nothing needs
the word framed in advance.

| phase | labels | what it does |
| --- | --- | --- |
| dig | `n0`–`n2` | the declaration records (both copies) and the frozen table parked |
| head | `n3`–`n6` | the four head numbers moved aside, **whole**, for the continuation |
| count | `n7`–`n8` | the word's count taken as a counter, its terminator dropped |
| slice | `n9`–`n10` | one letter moved aside per unit of the counter |
| frame | `n11`–`n15` | the head put back **below** the word, then the word framed as the word startup reads it — its letters, its terminator, its count |
| rebuild | `n16`–`n21` | the table and the records put back — then the word startup's own first label |

```
ruleSliceBound SM SL HD N LS = 4*SM + 2*SL + 2*HD + 2*LS + 3*N + 17
```

The rule's head and **everything after the word** — the rest of its targets, the rest of the rule
store, whatever is below — are kept under the word, where no later pass reads them.

### The exact theorems

```lean
ruleSlice_run states A source pop ntg loc push tail w :
  … RunsTo wProgram j
      (.n0, … edgeStore A.edges ‖ esep ‖ ruleHeadSyms … ‖ wordSyms push ‖ tail)
      (.k0, … edgeStore A.edges ‖ esep ‖ wordSyms push ‖ ssep ‖ ruleHeadSyms … ‖ tail)

rule_leadTable states A … source pop ntg loc push tail w … :
  … ∧ LayerDen states out (tableLookup (Obligation.leadTable states A push)) ∧ …
```

The record splits exactly as the slice reads it — `(encRule rr).map tok = ruleHeadSyms 1 0 2 1 ++
(wordSyms [0,1] ++ rest-of-targets)` is a `decide` in the regressions — so the input really is a
canonical `encRule` record. No externally prepared word, base layer, masks or intermediate table.

### Computed

| run | transitions | notes |
| --- | --- | --- |
| **two targets**, first word `[0, 1]`, remainder below | 8309 | head and remainder returned |
| **empty replacement word** (one target pushing nothing) | 1220 | count zero, no letter moved; the base layer |
| **duplicate and dead declarations**, nonzero unary letter, trailer | 2369 | trailer returned |

The suffix tables are checked against `Obligation.leadTable` of the target's word, position by
position. `ruleSliceBound 11 57 8 2 3 = 204`.

## One target's gather and join, on the machine

The suffix table a target's replacement word leads to is on the store stack and the target's
**location** is on the frame. The step turns that location into the one-element obligation set the
mask writer reads (its tag and the one-element count are three pushes), writes its mask with the
**same writer** every other mask here comes from — the writer's return is parameterized by the
mark the frame carries, so nothing is duplicated and the writer's cost is unchanged — makes that
mask the key a **keyed gather** selects the location's entry of the table with, and lets the
gather's own fold join it into the accumulator, deduplicated to the canonical cap. **No mask and
no entry is supplied.**

| phase | labels | what it does |
| --- | --- | --- |
| location | `j0`–`j3` | the location taken off the frame and laid down as a one-element obligation set |
| frame | `j4`–`j9` | the records parked, the table moved **into the frame** (two passes, in order), this step's mark written, the records back, the writer's accumulator marked |
| mask | `j10`–`j13` | the splitter's store dropped, the mask moved off the output stack, its terminator dropped, the mask made the gather's key |
| gather | `j14` → `sl0` | the comparison flag cleared, then the existing gather and its fold |

```
targetJoinBound W SM KQ NB SPT LOC
  = tailMaskBound W 1 (KQ+2) KQ + gatherJoinBound W NB W SPT
    + (2*SM + 2*SPT + 2*LOC + 2*W + KQ + 18)
```

The run ends at `.m1` — the merge the per-state loop already uses — with the **residual frame**
exactly `layerSyms stores ++ rest`: that is the re-entrant point a per-target loop comes back to.

### What it proves

```lean
targetJoin_cont states stores ent NB KQ loc rest w … :
  ∃ j w' res, j ≤ targetJoinBound … ∧
    RunsTo wProgram j (.j0, table on `str`, location then records on `cand`)
      (.m1, storeSyms (res.map maskToks) on `str`, layerSyms stores ++ rest on `cand`) ∧
    (∀ T, T ∈ joinAll states ent (canon states [inl loc]) (joinStart states)
            ↔ ∃ m ∈ res, T = maskOf states m) ∧
    res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧ res.length ≤ 2 ^ states.length
```

— exact membership against the **semantic target fold**, with the canonical cap and
duplicate-freedom. **Zero targets return the identity**: `joinAll states ent [] (joinStart states)
= joinStart states` and `joinStart states = [canon states []]`, the singleton canonical empty
obligation set (`zeroTargets_fold`, `joinStart_mem`).

### Computed

| run | transitions to the merge | result |
| --- | --- | --- |
| a target whose entry matters (`inl 1` over `gtab`) | 381 | `[{inr 1}]` |
| a **dead** target (`inl 7`, not declared) | 368 | `[∅]` — the identity, which is also the zero-target answer |
| the same target with a **trailer** below the table | 381 | the *same* count; the trailer comes back |
| duplicate declarations (`dstates`, `inr 0`'s position) | 264 | |

## The per-rule fold, from a carried accumulator

The machine's fold already takes **any** accumulator: `fold_run` starts from the masks on the
store stack and folds a framed sequence of option stores into them. So a rule's targets can be
joined one at a time into the accumulator carried from the targets already done — the fold input
is **not** always `Obligation.joinStart` (`targetFold_cont` restates this in per-rule terms).

### The three distinctions the loop turns on

Against `Obligation.joinAll` itself — the semantics of a rule, not of the machine:

* **zero targets return the carried accumulator** (`joinAll_nil_targets`), not `joinStart`;
* a target whose location is **off the declared domain** contributes the identity
  (`offDomain_identity`) — `canon states [q]` is empty there, so the accumulator passes through;
* a **declared** target whose suffix entry is **empty annihilates** the fold
  (`emptyEntry_annihilates`): there is nothing to conjoin with, so no obligation set survives —
  and once annihilated it stays so, whatever the remaining targets are (`joinAll_from_nil`).

The second and third are genuinely different, and only the second is an identity.

### Computed — on real machine folds

| run | transitions | result |
| --- | --- | --- |
| **two declared targets**, carried accumulator `{inr 0}`, entries `{inl 1}` and `{inr 1} / {inr 0}` | 258 | `{inl 1, inr 0, inr 1}`, `{inl 1, inr 0}` — both contribute |
| a **declared target with an empty entry** | 33 | nothing: annihilated |
| **zero targets** | 1 | the carried accumulator, unchanged |

The two-target answer is checked against `Obligation.joinAll`'s own for those entries and that
accumulator.

## The two routing changes, and the counted target loop

The two program changes named above are made here, each as a **dispatch that leaves the old run
exactly as it was** — which is why the only kernel counts that move are the ones whose program
genuinely gained a transition.

| change | where | absent | present |
| --- | --- | --- | --- |
| the gather's initialization | `sl0`, `sl1` read the head's backup | the identity accumulator is written, one clear bit a declaration, at the same cost | nothing is written: the store stack keeps what it was handed, and `ac0`/`ac1` lift the accumulator off the frame instead |
| the word driver's finish | `g18` → `gdp` reads the frame | the driver halts exactly as before (one transition more: the look itself) | the suffix table it computed is routed into the target step |
| the slice's mark | `n11m` reads the head's backup | no mark: the slice's own run is unchanged | the continuation's mark is written above the head the slice put back |
| the writer's return | `j7` reads the head's backup | the target step's own mark (`jmark`) | the carried accumulator's mark (`amark`), whose return sets the carry flag again |
| the fold's exit | `over` reads the sequence's end mark | `esep` halts and `kmark` merges, as before | `omark`, written by the carry path, hands over to the **target loop** |
| the slice's accumulator | `n11m` reads the head's backup | nothing is moved | the carried accumulator is written into the frame below the mark, where the route finds it |

The route (`rt0`–`rt17`) is what the finish's dispatch hands over to, and the loop (`lpz`,
`lp0`–`lp13`, `lh0`–`lh5`) is what the fold's exit hands back to:

| phase | labels | what it does |
| --- | --- | --- |
| accumulator | `rt0` | the carried accumulator taken off the frame — the slice put it there |
| dig | `rt1`–`rt4` | the rule's head is four unary numbers and this target's **location** is the last of them: the three above it moved aside, then the location |
| rebuild | `rt5`–`rt13` | the frame rebuilt from the bottom: the head, the frozen table, the declaration records **duplicated** (the writer consumes a copy, the other stays in the residual frame), the spent table's own end mark, then the accumulator where the gather's pass finds it |
| hand over | `rt14`–`rt17` | the writer's copy of the records laid on the frame, the location back on top, and the carry flag left for the writer's return |
| re-enter | `lpz`, `lpz2` | the spent suffix table moved off the frame and dropped |
| dig | `lp0`–`lp4` | the declaration records and the frozen table parked, the source and popped symbol moved aside, and one unit of the count taken — or the count found spent |
| rebuild | `lp5`–`lp13` | the head put back above the next target, the table marked for the word startup, the records duplicated, and the rule step asked for a continuation |
| halt | `lh0`–`lh5` | the count spent: the head, the table and the records handed back, and the machine halts with the accumulator |

```
targetRouteBound SM SL HD LOC SA = 2*HD + 2*LOC + 2*SA + 3*SM + SL + 17
ruleSliceAccBound SM SL HD N LS SA = ruleSliceBound SM SL HD N LS + (2*SA + 3)
targetLoopStepBound SM SL HD2 = 4*SM + 2*SL + 2*HD2 + 12      -- one turn's frame work
targetLoopHaltBound SM SL HD2 = 2*SM + 2*SL + 2*HD2 + 10      -- the count spent
targetLoopBound … NTG = NTG * targetIterBound … + targetLoopHaltBound …
targetJoinAccBound W SM KQ NB SPT LOC SA = targetJoinBound W SM KQ NB SPT LOC + (2*SA + 3)
wordPreBound SM SL SP = SP + SM + SL + 4        -- the word spent, up to the dispatch
```

### The exact theorems

The target step is now the **loop's body**: it starts with the carried accumulator on the store
stack — where the loop keeps it — and ends at the loop's head, with the spent suffix table
dropped.

```lean
ruleTarget_cont states A … source pop ntg loc push accM D tail w … :
  ∃ j w' res, j ≤ (slice-with-accumulator + prep + base + word-to-dispatch + finish
                     + route + target step + the spent table dropped) ∧
    RunsTo wProgram j
      (.n0, declarations ‖ declarations ‖ frozen edges ‖ ruleHeadSyms … ‖ wordSyms push ‖ tail,
             carried accumulator on `str`, rmark on the head's backup)
      (.lp0, storeSyms (res.map maskToks) on `str`,
             declarations ‖ ssep ‖ frozen edges ‖ ssep ‖ rest-of-head ‖ tail) ∧
    (∀ T, T ∈ Obligation.joinAll states
              (tableLookup (Obligation.leadTable states A push))
              (Saturation.canon states [inl loc]) D
            ↔ ∃ m ∈ res, T = maskOf states m) ∧
    res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧ res.length ≤ 2 ^ states.length
```

**Where the accumulator lives.** It cannot ride on a stack across an iteration: the base builder
and the layer runs own the store stack, and every scratch stack is drained by some pass of the
word driver. It cannot sit at a fixed depth of the frame either, because the route has to reach
it, and the word's extent is known only to the count-driven slice. So the loop keeps it on the
**store stack** between iterations and the **slice** writes it into the frame, under the
continuation's mark — the slice is the one pass that never touches the store stack — and the route
takes it off the top of the frame before it digs the head. That is the frame discipline the whole
loop turns on.

```lean
targets_loop states A … source pop trailer … :
  ∀ ts accM D w, ts.length ≤ NTG → (accM denotes D) → (ts' locations declared, caps) →
    ∃ j w' res, j ≤ ts.length * targetIterBound … + targetLoopHaltBound … ∧
      RunsTo wProgram j
        (.lp0, declarations ‖ frozen edges ‖ source ‖ pop ‖ count ts.length ‖ ts ‖ trailer,
               accumulator on `str`)
        (halted, storeSyms (res.map maskToks) on `str`,
                 declarations ‖ frozen edges ‖ source ‖ pop ‖ count 0 ‖ trailer) ∧
      (∀ T, T ∈ Obligation.joinAll states
                (fun tg => leadSetsDp states A (inl tg.location) tg.push) ts D
              ↔ ∃ m ∈ res, T = maskOf states m) ∧ …

ruleSets_machine states A … (r : Rule Nat Nat) trailer w … :
  ∃ j w' res, j ≤ targetLoopBound … r.targets.length ∧
    RunsTo wProgram j
      (.lp0, declarations ‖ frozen edges ‖ (encRule r).map tok ‖ trailer,
             storeSyms [maskToks (maskFor states [])] on `str`)
      (halted, storeSyms (res.map maskToks) on `str`,
               declarations ‖ frozen edges ‖ source ‖ pop ‖ count 0 ‖ trailer) ∧
    (∀ T, T ∈ Obligation.ruleSets states A r ↔ ∃ m ∈ res, T = maskOf states m) ∧
    res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧ res.length ≤ 2 ^ states.length
```

`Obligation.ruleSets` **is** the per-rule fold `Saturation.satCandidates` draws its obligation
sets from: `ruleSets_mem_satCandidates` turns each set the machine's masks denote into the edge
`⟨inl r.source, r.pop, T⟩` that the round proposes for this rule, in `satCandidates` itself. So
what is left before a machine round is the **serialization** of those edge records, not any more
semantics.

The loop's invariant is stated for an **arbitrary** carried accumulator and an arbitrary suffix of
the target list — that is what makes it an induction, and `ruleSets_machine` is its instance at
the identity accumulator and the whole list. Two hypotheses are what the agreement with `ruleSets`
costs, and they are exactly what a system's own round assumes
(`Obligation.mem_satCandidatesDp_iff`): the declaration list is **duplicate-free**, and every
target's location is **declared**. Both matter: the machine's step folds the entry of *every*
position the location's mask selects (so a state declared twice would fold its entry twice), and a
location off the declared domain leaves the accumulator unchanged where `ruleSets` annihilates it
(`leadSetsDp` is `[]` there, and a fold against nothing is nothing).

### Computed — whole rules, from their records

| run | transitions | result |
| --- | --- | --- |
| **two targets**, `⟨1,[0]⟩` then `⟨1,[1]⟩`, from the identity | 11725 | `{inr 0, inr 1}`, `{inr 1}` |
| the same, with two symbols of the **next rule** below the record | 11725 | the *same* count; the trailer comes back |
| a **declared target with an empty entry** (`⟨1,[1,1]⟩`) and a second target | 12914 | nothing: annihilated |
| **zero targets** | 152 | `{∅}` — the identity, which is `Obligation.joinStart` |

Each answer is `Obligation.ruleSets`' own, by `decide`, and the per-target entries are computed
too: `leadSetsDp … [0] = {{inr 0}, {inr 0, inr 1}, ∅}` and `leadSetsDp … [1] = {{inr 1}}`, so both
targets of the first run genuinely contribute — the first alone would leave three sets, the second
alone one. The record comes back with its count exhausted (`encNat 0`) and the trailer untouched.

### The shortest path on from here — not claimed

1. **The rule list**: this run per rule of the system, with the candidate stores concatenated —
   the same counted-loop shape as the target loop, one level up, over the encoded rule store.
2. **One full round**: those candidates are what the existing union loop consumes
   (`satStep_run`), one transfer from where the serializer leaves them.
4. **Finite capped iteration**: the round count that can change anything is bounded by
   `candidateEdges`' length; what is missing is the stability test — comparing the table's record
   count before and after a round is one pass over separated records — and a bounded repeat driven
   by a unary counter on a spare stack.
5. **Final acceptance**: `Checker.valid_reach_iff` reduces a valid query to a tabulated acceptance
   check on the fixed point, which on the machine is one more scan of that table against the
   query's encoded configuration.

None of 1–5 is built, and nothing here claims them. No saturation loop, no fixed point, no
reachability checker and no complexity-class claim.


## Candidate-edge serialization

The loop leaves a rule's obligation sets as **masks**. What a saturation round consumes is a store
of encoded edge records — `satStep_run`'s candidate list. The serializer writes the one into the
other, on the same machine and from the same frame: the rule's source and the symbol it pops are
still in the record, the declaration records are still in the frame, and each mask says which
declarations its edge's obligation list holds.

| change | where | flag absent | flag present |
| --- | --- | --- | --- |
| the loop's halt | `lp4` → new `lhd` reads the head of what follows the record | the count's terminator goes back and the loop halts exactly as before | the masks are written out as candidate records, the mark consumed |

| phase | labels | what it does |
| --- | --- | --- |
| setup | `cq0`–`cq7` | the rule's head put back on the frame **and** kept, the frozen table and the records put back, the kept head turned around twice so it reads in order, and the control tag written above it — the prefix every record starts with |
| mask | `cs0`, `cs1` | the next mask taken off the store and laid out in declaration order |
| walk | `ce1`, `ce2` | one transition a bit and one a declaration symbol: every record copied back, the selected ones copied out and **counted** — one unit of the target list's count per selected position |
| record | `ce3`–`ce9` | the prefix (once out, once kept), the count, its terminator, the selected declarations in declaration order, the record separator — then the prefix and the declarations put back |
| finish | `csf`–`csf3` | the kept prefix dropped and the records laid on the store stack, in the order the masks stood in |

```
candSetupBound SM SL PF = SM + SL + 3*PF + 5
candStepBound SM W PF   = 4*SM + 4*W + 2*PF + 11
candFinishBound PF SC   = PF + SC + 4
candBound SM SL W PF SC NB = candSetupBound + NB * candStepBound + candFinishBound
```

### What one record is

```lean
candRec_syms source pop T :
  recSyms (encEdge ⟨inl source, pop, T⟩)
    = candPrefix source pop                       -- the source tagged, the symbol popped
      ++ (replicate T.length (tok u) ++ tok s     -- the target list's own unary count
        :: ((T.flatMap encState).map tok ++ [sep]))   -- the targets, then the separator
```

Nothing is precomputed: the count is taken by **counting the positions the mask selects** as it is
walked against the declaration records, and those records are the frame's own — the walk copies
each back as it goes, so the frame is restored exactly and the next mask reads the same
declarations.

### The exact theorem

```lean
ruleCandidates_machine states A … (r : Rule Nat Nat) trailer w … :
  ∃ j w' cands, j ≤ (the loop) + 1 + candBound … ∧
    RunsTo wProgram j
      (.lp0, declarations ‖ frozen edges ‖ (encRule r).map tok ‖ cmark ‖ trailer,
             serialized joinStart on `str`)
      (halted, edgeStore cands on `str`,
               declarations ‖ frozen edges ‖ source ‖ pop ‖ count 0 ‖ trailer) ∧
    (∀ e, e ∈ cands ↔ ∃ T ∈ Obligation.ruleSets states A r,
            e = ⟨inl r.source, r.pop, T⟩) ∧
    cands.length ≤ 2 ^ states.length ∧
    (∀ e ∈ cands, e.source = inl r.source ∧ e.letter = r.pop
      ∧ ∃ T, e.targets = Saturation.canon states T)

candEdges_satCandidates … :
  e ∈ cands ↔ e ∈ Saturation.satCandidates states ⟨[r]⟩ A
```

So the records really are the rule's slice of the round's candidates — against
`Saturation.satCandidates` itself, not the DP form, for the system whose only rule is this one.
The targets are canonical because the masks are (`maskOf_maskFor`), which is what the
duplicate-free declaration list buys; the cap is the fold's own.

### Computed — the records, from the rules

| run | transitions | records |
| --- | --- | --- |
| **two targets** (two masks) | **11883** | `⟨inl 1, 0, {inr 0, inr 1}⟩`, `⟨inl 1, 0, {inr 1}⟩` |
| the same with the **next rule's bytes** below the mark | 11883 | the *same* count; the trailer comes back |
| **zero targets** — the **empty obligation set** | 224 | one record, `⟨inl 1, 0, ∅⟩`, with a zero target count |
| an **annihilated** fold (a declared target with an empty entry) | 12930 | **no** records: the store is empty |
| **mixed tags at index 1** (`inl 1` and `inr 1` both selected) | 7095 | `⟨inl 1, 0, {inl 1, inr 1}⟩` — the tags kept apart by `encState` |

The first and the last are checked **both ways** against `Saturation.satCandidates` of the
one-rule system. The original enumeration repeats one of the two-target edges, which is why
membership — not list equality — is what the theorem states.

### What the candidate serializer does not do

1. **The round.** Those candidates are what `satStep_run`'s union loop consumes: it wants them on
   the candidate stack with the table on the store stack, which is one exchange from where this
   run leaves them.
2. **Finite capped iteration and the acceptance check**, as before.

Neither is built, and nothing claims them. No round, no fixed point, no reachability and no
complexity-class claim.

## The counted rule-list driver

A system is a counted list of rules, encoded canonically: `Encode.encListWith Encode.encRule` is
the count, then the rules' own records, **with nothing between them**. A driver over that list
has to answer three questions without being told the answer, and each one was a real obstacle.

| Question | The answer the machine has |
| --- | --- |
| Where does a rule's bytes end? | Its **own** target count — spent by its own loop |
| Where is the accumulator? | Below the driver's mark, past rules of unknown length |
| What does a rule's fold start from? | One clear bit a declaration record, written on the way back |
| What is left of the list after a round? | A second copy the entry writes below everything it touches |

### The dispatch, flipped

The target loop's halt used to read a **serializer mark** at the head of what follows a rule's
record: present, the fold's masks were written out; absent, the loop halted. A rule-list driver
cannot write that mark. Nothing but the rule's own count knows where its bytes end, and that is
known only once the loop has run — by which time the mark would have had to be there already.
Parking a continuation mark on a scratch stack does not work either: every stack the loop leaves
alone at its halt is drained by some pass inside it.

So the dispatch is flipped. The **halt mark** (`WSym.hmark`), or the end of the frame, halts the
loop exactly as before — `targetHalt_run`'s hypothesis became `∀ x ∈ trailer.head?, x = hmark` —
and **anything else**, including the next rule's first byte, asks for the candidate records. What
was read is pushed back either way, so the next rule's bytes are untouched. Every frozen kernel
count of the halting runs is unchanged: the dispatch is still one transition.

### One turn

`.dr0`–`.dv3` **dig**: the declaration records and the frozen table are parked, the rule just run
is dropped from the record store (three counted drops: its source, the symbol it pops, its
exhausted count), and the rules still to run are moved aside up to the driver's mark `WSym.pmark`,
which brings the list's own count to the top of the frame.

`.dv4`–`.dv14` **turn**: one unit of that count is read. The records the rule's serializer just
wrote are moved off the store stack and prepended to the accumulator; the count, the mark, the
rules, the table and the declaration records go back. The last of those passes pushes one
`tok u` onto the store stack per record separator it hands back — which is exactly
`storeSyms [maskToks (maskFor states [])]`, the identity accumulator, by `zeroStore_syms`. The
next rule's fold starts from an accumulator the machine wrote.

`.df0`–`.df11` **finish**: the count's terminator is read without a rule being touched, the last
records are prepended, the whole accumulator is laid on the store stack, and the frame — the
declarations, the frozen table, the exhausted count and the trailer — is handed back.

`.dv0`–`.ds11` **entry**: the declaration records and the frozen table are parked, the rules are
moved aside **twice** — one copy for the driver to consume, one written back below everything the
driver touches, with the list's own count kept above it — and the working count is put back below
the mark that says what to do when the list is spent. The kept copy is the input's own bytes,
moved: nothing in it is Lean-computed, and it is what makes a second round possible without a
fresh copy being supplied.

`.dfm` **the list spent, dispatched**: the head of what the driver carries below its accumulator
is read and left in place. The round's mark hands the records and the snapshot to the union loop;
anything else halts the driver exactly as before.

### The exact theorems

```lean
theorem ruleList_machine (states) (A) (sys : System Nat Nat) (RB SC HD : Nat) (tail) (w)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD) :
    ∃ j w' cands,
      j ≤ ruleListSetupBound … + ruleListBound … RB sys.rules.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ .ssep :: (edgeStore A.edges ++ .ssep
            :: ((encListWith encRule sys.rules).map WSym.tok ++ (.ssep :: tail)))) …))
        (whlt w' (wska [] [] (edgeStore cands) []
          (stateStore states ++ .ssep :: (edgeStore A.edges ++ .ssep
            :: (WSym.tok Tok.s :: tail))) …)) ∧
      (∀ e, e ∈ cands ↔ ∃ r ∈ sys.rules, ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩) ∧
      (∀ e ∈ cands, ∃ T, e.targets = Saturation.canon states T)
```

and against the round itself:

```lean
theorem satCandidates_machine … : … ∧ (∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A)
```

`ruleRuns states A RB SC r` is one rule's run — the hypothesis the induction carries — and it is
exactly `ruleCandidates_machine`'s conclusion: `ruleRuns_of_fits` discharges it from the caps a
caller already keeps, so the hypothesis is not an assumption about what the machine can do.

The loop is proved by induction on an **arbitrary** suffix of the rule list, arbitrary records
already written and an arbitrary accumulator, with the list's count, the rules still to run and
the accumulator's size each capped (`CT`, `RS`, `SC`), and the per-turn charge
`ruleListStepBound SM SL RS CT SC HD + RB`.

### Computed — a whole system, from its encoded list

| System | Transitions | What it shows |
| --- | --- | --- |
| `⟨[]⟩` | 167 | an empty list proposes **nothing** — not the empty obligation set |
| `⟨[lr0, lr2]⟩` | 12 809 | three records, both rules' outputs, last rule first |
| `⟨[lr0, lr0]⟩` | 1 017 | the **same** edge from two rules: both records kept |
| `⟨[lr0, lr0]⟩` + trailer | 1 017 | the same count, the kept list and the trailer back |

The store is the round's candidate set member for member, and *not* the enumeration's list: the
turns write the last rule first, which is why the theorem is stated by membership. Duplicates are
kept — suppressing them is the union's business, and the round below shows the union doing it.
Charges: `ruleListSetupBound 11 57 20 2 = 132`, `ruleListStepBound 11 57 20 2 9 4 = 219`,
`ruleListDigBound 9 18 = 41`, `ruleListHaltBound 11 57 18 = 96`.

## One whole saturation round

The driver's finish is now **routed into the union loop that already exists**, on the same
`FinTM2`, and that closes a round: generation against a frozen snapshot, then one insertion pass
into the table that snapshot initializes.

### The transfer

At the dispatch the spent list reaches, the frame holds exactly what a round needs, and in the
right places: the candidate store is on the pending stack **reversed** (the finish's own scan put
it there), the frozen snapshot is parked reversed, the declaration records are parked reversed,
and what the driver carries — the round's mark, the kept rule list, the trailer — is on the frame.
Eleven transfers later (`.rn0`–`.rn10`):

* the consumed count's terminator is dropped;
* the kept rule list is turned around below the round's mark, so the mark ends up where the
  **next** round's entry reads it;
* the declaration records go back;
* the union loop's own stop mark (`StopMark.mark`) is written, so everything below it — the
  declarations, the kept list, the trailer — survives the round untouched;
* the candidate records are laid above it **in order**, record for record and token for token:
  one reversal in the finish, one here;
* and the snapshot is laid on the store stack, where it becomes the round's **mutable** table.

That is the union loop's entry, exactly: `wsk [] [] (edgeStore A.edges) [] (edgeStore cands ++
ssep :: after) []`.

### The exact theorem

```lean
theorem satRound_machine (states) (A) (sys : System Nat Nat) (RB SC HD W : Nat) (trailer) (w)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r) (hHD …) (hes …) (hcs …) (hstates …)
    (hroots …) :
    ∃ j w' es cands,
      j ≤ satRoundBound … W A.edges.length cands.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ .ssep :: (edgeStore A.edges ++ .ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (.ssep :: WSym.xmark :: trailer)))) …))
        (wcfg .over w' (wsk [] [] (edgeStore es) []
          (stateStore states ++ .ssep :: ((encListWith encRule sys.rules).map WSym.tok
            ++ .ssep :: WSym.xmark :: trailer)) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys A).edges) ∧
      (A.edges.Nodup → es.Nodup) ∧
      (∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A)
```

The membership half is `driver_insertAll_satStep` — inserting the driver's records into the
snapshot gives `Saturation.satStep`'s edges — composed with the driver's own membership theorem;
duplicate-freedom is `insertAll_nodup`. The charge is
`ruleListSetupBound + ruleListLoopBound + roundTransferBound + unionBound`, every pass counted,
with the transfer at `2·CP + SM + SL + AC + 15`.

The exit is **reusable**: the new table is on the store stack and the frame holds the
declarations, the canonically encoded rule list and the trailer — the next round's entry with the
table region missing.

### Computed — rounds, from the list to the table

| System | Transitions | What it shows |
| --- | --- | --- |
| `⟨[]⟩` | 175 | no candidates: the round's table **is** the snapshot |
| `⟨[lr0, lr0]⟩` | 1 269 | the same edge twice, already present: inserted once, table unchanged |
| `⟨[lr0, lr2]⟩` | 13 418 | a **genuinely new** edge: seven edges where the snapshot had six, duplicate-free, `satStep`'s set member for member |
| `⟨[lr0, lr2]⟩` + trailer | 13 418 | the same count, the kept list and the trailer back |

Charge: `roundTransferBound 11 57 18 20 = 141`.

### The snapshot is frozen, and what that costs

Generation reads the snapshot, not the table the round is building. `lrE` — pops a symbol no edge
of `lA2` carries, reads `[0]` from `inl 1` — proposes three edges against the snapshot; against
the table **after** one round it proposes a fourth, `⟨inl 1, 2, {inr 1}⟩`, which is in neither the
snapshot nor the first round's candidates, because `lr2` only adds `⟨inl 1, 0, {inr 1}⟩` during
that round. One round is one generation against one frozen table. That fourth edge is what a
second round is for, and nothing here claims it.

## The bounded iteration

The round's exit is the next round's entry with only the table region missing. The iteration's
turn closes that gap, and the loop is counted.

### The turn

`.over`'s dispatch gains one branch: the **iteration's mark**, which the round's transfer writes
just above the frame it rebuilds, routes the union loop's exit to `.it0` instead of halting. From
there (`.it0`–`.it10`, or `.ith0`–`.ith4` when the count is spent):

* the declaration records and the system's rule list are parked, the round's mark is dropped, and
  **one symbol of the carried count is read**;
* a unit spent: the mark and the separators go back, the rule list goes back, the round's table is
  moved from the store stack **into** the frame in order (two passes, so its own order survives),
  the declarations go back — and that is the round entry again, with the store stack empty;
* the terminator: the count goes back where it was, the frame is handed back exactly as it came,
  and the machine halts with the last round's table on the store stack.

The count lives below the round's mark, inside what the driver carries and the union loop keeps
below its stop mark, so no round touches it. Only **one** encoded rule list is ever present: the
copy the driver's entry keeps.

### Edge membership is all a round reads

A machine that inserts candidates one record at a time leaves a table that is *member-equal* to
`satStep`'s, not equal to it — so iterating needs to know that a round depends on its table only
through membership. It does: `Automaton.Leads` mentions the automaton only through
`e ∈ A.edges`, and `Saturation.leads_edges_congr`, `satCandidates_mem_congr`, `satStep_mem_congr`
and `saturate_mem_congr` carry that through the round and the iteration. With
`saturate_succ_shift` (rounding then iterating is iterating then rounding) that is exactly what
the loop's induction needs.

### The exact theorem

```lean
theorem satIter_machine (states) (sys) (A) (RD TB k : Nat) (trailer) (w)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ B es, P B → (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) →
      es.Nodup → (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB) :
    ∃ j w' es,
      j ≤ satIterBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length TB RD k ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys ((encNat k).map WSym.tok) trailer) []))
        (whlt w' (wsk [] [] (edgeStore es) []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A k).edges) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB
```

`roundRuns` is one round's run — `satRound_machine`'s own conclusion, which
`roundRuns_of_satRound` discharges from the caps a caller already keeps — assumed for **every**
table the iteration reaches. That is what makes the charge `RD` and the record bound `TB` uniform
over the rounds, and the loop's own charge a product:
`K · (iterDigBound + iterStepBound + RD + 1) + (iterDigBound + iterStopBound)`.

The count is supplied **encoded**, as data on the frame. Computing a sufficient count from the raw
input is a different obligation, and `satIter_machine` claims only the rounds it is given.

And a sufficient count needs no stability test. The edge universe over the declared states and
the system's letters is finite, and `Saturation.satClosed_saturate_of_le` makes every round at or
past `|states| · (|letters| · 2 ^ |states|)` saturated — so `satIter_satClosed` carries that many
rounds and the table the machine halts with denotes a **`Saturation.SatClosed`** automaton, member
for member. That is fixed-point membership, with no stability test anywhere in the machine.
`satIter_fixed` is the general form: if round `k + 1` adds nothing, what the machine leaves holds
every edge of every later round — conditional on a stability it does not decide. Both bound
**rounds** only: the count is still supplied encoded, and the work inside a round is charged
separately by `RD`.

### Computed — rounds, counted

| Run | Transitions | What it shows |
| --- | --- | --- |
| `⟨[lr0, lr2]⟩`, fuel 0 | 79 | zero rounds: the table is the input's, the frame handed back |
| `⟨[lr0, lr2]⟩`, fuel 1 | 13 693 | one round, `Saturation.saturate … 1` member for member |
| `⟨[lrP, lrQ]⟩`, fuel 1 | 7 009 | the first round **cannot** see the edge it is itself adding |
| `⟨[lrP, lrQ]⟩`, fuel 2 | 15 366 | the second round proposes it: `⟨inl 1, 2, ∅⟩` arrives |
| `⟨[lrP, lrQ]⟩`, fuel 1 + trailer | 7 009 | the same count, the trailer back |

`lrP = ⟨1, 1, []⟩` adds `⟨inl 1, 1, ∅⟩`, which the snapshot lacks; `lrQ = ⟨1, 2, [⟨1, [1]⟩]⟩`
reads that same letter from `inl 1`, so the delayed edge `⟨inl 1, 2, ∅⟩` is in the machine's table
after two rounds and in neither the machine's nor the semantics' first round. Charges:
`iterDigBound 11 20 = 35`, `iterStepBound 11 20 57 = 152`, `iterStopBound 11 20 = 36`.

### What the iteration itself does not do

1. **Deciding stability.** Comparing two tables on the machine is not built, and with a valid
   fixed bound it is not needed. What is **not** claimed is that any count smaller than the
   finite-universe bound suffices.
2. **Acceptance**, as before.

Neither is built. No full reachability and no complexity-class claim.

## The fuel, computed on the machine

`satIter_machine` reads its round count off the frame. That count is now **computed there**, from
the canonical data the instance already carries: nothing exponential is supplied.

### Three passes and three loops

| Pass | What it reads | What it writes |
| --- | --- | --- |
| `tally` | a framed store | one `u` per record — the number, off the records themselves |
| `dbl` | a unary number | the same number twice over |
| `tick` | a counter | one unit spent, or the exit |

`.fg0`–`.fg3` **dig and count**: the declaration records are parked and counted, the snapshot and
the rule list are parked, the letter records are parked and counted. Both factors come off the
records; nothing is handed to the machine as a number.

`.fg5`–`.fg7` **the doubling loop**: one pass a declaration, each pass linear in the value it
doubles, leaving `2 ^ |states|`. `.fg8`–`.fg10` **the first multiplication**: one copy of that per
letter, leaving `|letters| · 2 ^ |states|`. `.fg12`–`.fg13` count the declarations **again**, off
the records themselves, and `.fg14`–`.fg16` **the second multiplication** leaves
`|states| · (|letters| · 2 ^ |states|)` — `Saturation.satClosed_saturate_of_le`'s own round bound.

`.fg18`–`.fg26` **build the frame**: the letter records go back below everything the rounds touch,
the count is written with its terminator where the loop reads it, the rule list and the round's
mark go back, the snapshot is laid on the store stack, and the declarations go back. That is the
iteration's entry, exactly.

### Where the letter scope comes from

The letters arrive as a **canonical counted letter region** — `letterStore letters`, the encoding
the replacement-word machinery already uses — sitting between the rule list and the trailer. The
generator counts its records. That region is part of the **prepared** query data: reading it (and
the declarations, the rules and the snapshot) out of a *raw query* is
[the validator's](pds-validator.md) job, and that integration is **not** done here. The
distinction matters and is kept explicit in the theorem's own input (`genFrame`).

### The exact theorems

```lean
theorem fuelGen_run (states) (sys) (A) (letters) (trailer) (w) :
    ∃ j w',
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (genFrame states sys A letters trailer) …))
        (wcfg .it0 w' (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys
            ((encNat (states.length * (letters.length * 2 ^ states.length))).map WSym.tok)
            (letterStore letters ++ .ssep :: trailer)) []))
```

and, composed with the iteration at that count:

```lean
theorem satQuery_machine … :
    ∃ j w' es, j ≤ fuelGenBound … + satIterBound … ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (genFrame states sys A letters trailer) …))
        (whlt w' (wsk [] [] (edgeStore es) [] (iterFrame states sys ((encNat 0).map WSym.tok) …)
          [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A K).edges) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A K) ∧ es.Nodup ∧ …
```

— one run from the prepared canonical query regions **with no fuel** to a **saturated** edge
store. The uniform obligations stay visible in the hypotheses: `roundRuns` for every table the
rounds reach (one round's charge `RD`, the intermediate record bound `TB`), that predicate's
closure under a round, and the finite-universe facts.

The charge is `fuelDigBound + 1 + fuelDoubleBound + fuelMulBound + … + fuelFrameBound`, every
pass counted, in terms of the input regions' lengths and the two counts the machine reads off
them. It is **exponential in the declaration count** — as the fuel it writes is.

### Computed — the generator, and whole queries

| Run | Transitions | What it shows |
| --- | --- | --- |
| no letters, one declaration | 54 → count 0 | an empty factor: the product is zero, and the loop runs no round (79 to the halt) |
| no declarations, one letter | 42 → count 0 | the other empty factor (61 to the halt) |
| one declaration, one letter | 73 → count **2** | a nontrivial factor: doubling gives 2, both multiplications by one |
| the same, to the halt | 613 | two rounds on an **empty** table: `⟨inl 0, 0, ∅⟩` derived, then nothing — saturated |
| the same with a trailer | 613 | the same count, the trailer back |

Charges: `fuelDoubleBound 3 = 34`, `fuelMulBound 8 2 = 39`, `fuelGenBound 4 0 6 3 1 1 = 85`.

### What the fuel generator does not do

1. **Raw-query validator integration.** The prepared regions are the input; reading them out of a
   raw query and composing the two machines is the handoff spelled out below. Not built.
2. **Any complexity-class statement.** The generator's bound is exponential in the declaration
   count, the round charge is assumed uniformly, and nothing here is a time bound for a query. No
   EXPTIME claim follows.

Neither is built, and nothing claims them. The generator's exit **is** wired into the query run:
see the end-to-end section below.

## The acceptance decision

After saturation, a query is one question: reading the initial stack word from the initial control
state, is some obligation set **entirely final**? The suffix table the word machinery builds holds
those sets as masks, one slot per declaration (`word_leadTable`'s `LayerDen`). This pass decides
the slot.

### The final mask is written, not supplied

The writer that produces an edge's mask produces this one, from the **final-state declarations**
against the declaration records — and its return (`.c8`) gains one branch, the acceptance mark, so
the decision begins with the final mask on the output stack and the flag set. No mask, no final
mask and no answer is computed in Lean.

### The decision

`.ay0` walks one obligation set against the final mask, one declaration at a time:

* a **set** bit the final mask does not carry clears the flag, and what is walked of the final
  mask is parked so the next set can have it back;
* the record's separator with the flag still **set** accepts;
* the entry's own end — no sets at all — **rejects**.

An empty obligation set has no set bits, so it accepts: that is the difference between "one
choice, demanding nothing" and "no choices", and the machine makes it. The answer is a token on
the key stack, `s` or `u`, with the final-state declarations and the trailer preserved.

### The exact theorems

```lean
theorem accept_run (states finals) (ms : List (List Bool)) (KQ) (rest) (w)
    (hKQ …) (hms : ∀ m ∈ ms, m.length = states.length) :
    ∃ j w', j ≤ maskBound … + acceptBound states.length ms.length … ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore finals) []
          (stateStore states ++ .ssep :: .ymark
            :: (storeSyms (ms.map maskToks) ++ .ssep :: rest)) …))
        (whlt w' (wska [bitSym (decide (∃ m ∈ ms, ∀ q ∈ maskOf states m, q ∈ finals))] []
          (stateStore finals) [] rest …))
```

and against the repository's own semantics:

```lean
theorem accepts_machine … (hden : ∀ T, T ∈ Obligation.leadSetsDp states A q₀ word
      ↔ ∃ b ∈ ms, T = maskOf states b) :
    ∃ j w', … ∧ RunsTo wProgram j (…) (whlt w' (wska [bitSym (acceptsCheck A q₀ word)] …)) 
```

`Saturation.acceptsCheck_eq_true_iff` makes that `A.Accepts q₀ word` exactly. The semantic step is
new and small: **acceptance is a final obligation set** —
`Saturation.accepts_iff_exists_leads_final` — with `leads_mem_states` and `mem_canon_iff_of_subset`
carrying the DP's canonicalization across, and `Obligation.mem_leadSetsDp_iff` relating the slot
to `Automaton.Leads`.

`hden` is exactly what a layer slot denotes: `layerDen_mem` reads it off `LayerDen`, which is what
`word_leadTable` proves of the whole layer. That is the **interface** between the word run and
this pass.

### Computed — accept, reject, and what saturation decides

| Run | Transitions | Answer |
| --- | --- | --- |
| one set `{inr 0}`, final | 95 | `s` |
| one set `{inr 1}`, not final | 99 | `u` |
| the **empty** obligation set | 95 | `s` |
| **no** sets at all | 93 | `u` |
| `{inr 1}` then the empty set | 101 | `s` — the second is tried |
| the first run with a trailer | 95 | `s`, trailer back |
| `lA2`'s slot for `inl 1` reading `1` | 152 | `u` |
| the **saturated** table's slot, same query | 155 | `s` |

The last two are the point: `lA2` reading `1` from `inl 1` leads only to `{inr 1}`, which is not
final; one round of `⟨[lrP]⟩` adds `⟨inl 1, 1, ∅⟩`, so the same reading also leads to the empty
set, and the same pass accepts. Charges: `acceptStepBound 3 = 8`, `acceptBound 3 2 9 = 50`.

### What the acceptance pass does not do

1. **The coupling to the word run** — built, in the section below. This pass itself takes **one
   slot** as a mask store on the frame; `couple_run` selects that slot out of the whole serialized
   layer by the initial control tag, and `wordAccept_machine` is the word run and this pass in one.
   `layerDen_mem` remains the interface between them.
2. **The raw-query validator handoff**, as everywhere in this topic.
3. **Any complexity-class statement.** The decision's charge is linear in the entry and the
   declarations; the saturation before it is charged separately and is exponential in the
   declaration count. No end-to-end query bound, no EXPTIME claim.

The typed raw boundary in item 1 is built. Its finite-stack continuation and the bounds and
complexity claims in items 2–3 remain outside this module.

## The word run, coupled to the acceptance decision

`word_leadTable` leaves the **whole** suffix table on the store stack, as a serialized layer: one
store per declared state. The acceptance pass decides **one** slot. The coupling is the join, and
it is on the machine.

### Keyed by a record, not by an index

The word driver's finish (`.gdp`) gains one branch, the coupling's mark. It routes to a setup that
drops the frozen edge store, takes the canonical encoded initial control tag off the frame and
lays it on the **store stack** — where the mask writer reads its target — and lays the suffix table
back on the frame above a second copy of the declaration records, the final-state declarations and
the trailer. What is left is the mask writer's own entry, so the **same writer** the edge machinery
uses produces the one-state mask of the tag against the declaration records, and its return (`.c8`)
gains one branch, the coupling's mark again.

Because the tag is compared as an **encoded record**, `inl 1` and `inr 1` are told apart: an
index-keyed selection could not. No slot index, no slot contents and no mask is supplied.

### The selection scan

`.kg4` holds that mask on the key stack and walks the layer, one bit a store:

* a **set** bit keeps the store, in order, on the output stack;
* a **clear** bit drops it;
* the mask running out stops the scan — and the mask has one bit per declaration while the layer
  has one store per declaration, so that is exactly where the layer ends.

Then the handoff: the dropped stores are discarded, the final-state declarations go on the store
stack, and the surviving store, the acceptance mark and the declaration records go back on the
frame. That is the acceptance pass's own entry, with the trailer untouched below it.

### The exact theorems

The selection is `selectStores`, the repository's own gather selection, and for a duplicate-free
declaration list one declaration's mask selects exactly its own slot:

```lean
theorem selectStores_maskFor_single (q₀) : ∀ states stores,
    stores.length = states.length → states.Nodup → q₀ ∈ states →
    ∃ ms, selectStores (maskFor states [q₀]) stores = [ms] ∧ (q₀, ms) ∈ states.zip stores
```

which is exactly the pairing `layerDen_mem` reads `hden` off. The run from the word driver's finish
to the answer:

```lean
theorem couple_run (states) (A) (q₀) (word) (stores) (slot) (KQ NB) (trailer) (w)
    (hsel : selectStores (maskFor states [q₀]) stores = [slot]) …
    (hden : ∀ T, T ∈ Obligation.leadSetsDp states A q₀ word ↔ ∃ b ∈ slot, T = maskOf states b) :
    ∃ j w', j ≤ coupleBound … ∧
      RunsTo wProgram j
        (wcfg .g18 w (wska [] (stateStore states).reverse (layerSyms stores)
          (stateStore states).reverse
          (.zmark :: (stateStore [q₀] ++ .ssep :: (stateStore A.final ++ .ssep :: trailer))) …))
        (whlt w' (wska [bitSym (acceptsCheck A q₀ word)] [] (stateStore A.final) [] trailer …))
```

and the two in one run, from the canonical word and nothing else:

```lean
theorem wordAccept_machine (states) (A) (q₀) … (word) (stores) (trailer) (w)
    (hnd : states.Nodup) (hq₀ : q₀ ∈ states) … :
    ∃ j w', j ≤ wordBound … + coupleBound … ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ .ssep :: (edgeStore A.edges ++ .esep
            :: (letterStore word.reverse ++ .ssep :: (.zmark
              :: (stateStore [q₀] ++ .ssep :: (stateStore A.final ++ .ssep :: trailer)))))) …))
        (whlt w' (wska [bitSym (acceptsCheck A q₀ word)] [] (stateStore A.final) [] trailer …))
```

`Saturation.acceptsCheck_eq_true_iff` makes that Boolean `A.Accepts q₀ word` exactly. `hnd` is the
only assumption beyond the word run's own: a duplicate-free declaration list is what makes one
declaration's mask select one slot.

### Computed — the selection, and the answer it changes

| Run | Transitions | Answer |
| --- | --- | --- |
| tag `inr 1`, the **second** slot of a two-slot layer | 304 | `s` |
| tag `inr 0`, the **first** slot of the same layer | 303 | `u` |
| tag `inr 1` against `[inl 1, inr 1]` | 329 | `s` |
| tag `inl 1`, same index, same layer | 333 | `u` |
| the **base** layer (the empty word) from `inr 0` | 298 | `s` |
| the base layer from `inr 1` | 307 | `u` |
| `lA2`'s real table for `1`, tag `inl 1` | 508 | `u` |
| the **saturated** automaton's table, same query | 527 | `s` |
| the first run with a trailer | 304 | `s`, trailer back |

Rows one and two read the **same layer** and differ only in the tag; rows three and four differ
only in the tag's *constructor* at the same index. Charges: `coupleSelBound 6 2 = 9`,
`coupleMoveBound 2 6 1 4 6 4 = 120`.

### What the coupling does not do

1. **Raw-query validation**, as everywhere in this topic: the regions are the prepared canonical
   ones.
2. **Any complexity-class statement.** No EXPTIME claim.

Neither is built, and nothing claims them. The saturation exit **is** wired into this run, in the
section below.

## The prepared query, end to end

The fuel generator and the bounded iteration leave a **saturated** edge store on the store stack.
The word startup, the base builder, the word driver and the acceptance coupling take a canonically
encoded word to the exact Boolean of `Automaton.Accepts`. This section is the join, on the same
machine, in one run.

### What rides through saturation, and where the marks are

The query's own regions sit below the generator's frame, with the **query's mark** at their head:

```
queryFrame = declarations ‖ ssep ‖ edge store ‖ ssep ‖ rule list ‖ ssep
             ‖ letter records ‖ ssep
             ‖ vmark ‖ word (canonically encoded) ‖ ssep ‖ zmark
             ‖ initial control tag ‖ ssep ‖ final-state declarations ‖ ssep ‖ trailer
```

The fuel pass reads the declarations, the letters and the rules; the rounds read the declarations,
the rule list and the carried count. **Nothing** either of them does touches the word, the tag, the
finals or the trailer: they ride below, untouched, and come back.

Two dispatches make the join, and **neither costs a transition**, because both are nested inside
statements the machine already executes:

* the generator (`.fg18`, `.fg20`) takes the query's mark off the trailer when it reaches it, parks
  it on a stack it has just emptied, and writes it back **above** the letter records — right next
  to the count's own terminator, which is the one place the iteration's stop can see in one look;
* the iteration's stop (`.ith0`) reads it there: a mark hands the saturated table and the query's
  regions to the transfer, and **anything else — including nothing at all — is put back exactly as
  it was and the machine halts**, as before.

That last clause is why the previous milestones' runs are unchanged: every frozen count in the
iteration and fuel sections below is the same number it was.

### The handoff

`.qc0`–`.qc10`: the spent rule list is dropped, the letter records are taken off the frame and
dropped — the letter scope is what the fuel was computed from, and the word run reads the word —
the saturated table is moved off the store stack into the word driver's own **edge region** (two
order-preserving passes), and the declaration records are laid down **twice**, because the base
builder consumes one copy. That is the word startup's own entry, `.k0`, exactly.

```
queryMoveBound SM TB RL LS = RL + 2*LS + 2*TB + 3*SM + 11
```

### The exact theorems

The iteration's loop is now stated without its finish, so the halt and the handoff share it:

```lean
satIter_rounds … : ∀ k B w, P B → B.edges.Nodup → … →
  ∃ j w' es, j ≤ satRoundsBound … ∧
    RunsTo wProgram j (.it0, table B, iterFrame … (encNat k) trailer)
                      (.it0, table es, iterFrame … (encNat 0) trailer) ∧
    (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys B k).edges) ∧ …
iterStop_cont … : RunsTo wProgram (iterDigBound … + 1)
  (.it0, tbl, iterFrame … (encNat 0) (vmark :: trailer)) (.qc0, …)
fuelGenQ_run … : … (.fg0, genFrame … (vmark :: rest))
  (.it0, snapshot, iterFrame … (encNat K) (vmark :: (letters ‖ ssep ‖ rest)))
```

and the word side, from a canonically encoded word with nothing precomputed:

```lean
canonWord_accept states A q₀ … word trailer w … :
  ∃ j w', j ≤ wordPrepBound … + (baseBound … + (wordBound … + coupleBound …)) ∧
    RunsTo wProgram j
      (.k0, startFrame states A q₀ word trailer)
      (halted, [bitSym (acceptsCheck A q₀ word)] on `key`, finals on `str`, trailer on `cand`)
```

Then the whole query:

```lean
query_machine states letters sys A q₀ word RD TB JW trailer w P
    (hruns …) (hclosed …) (hA …) (hnd …) (hTB …) (huniv …) (hsource …) (hpop …) (hroots …)
    (hword : ∀ es, (∀ x, x ∈ es ↔ x ∈ (saturate states sys A K).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → wordAccepts states q₀ word trailer JW ⟨es, A.final⟩) :
  ∃ j w', j ≤ queryBound … ∧
    RunsTo wProgram j
      (.fg0, queryFrame states sys A letters q₀ word trailer)
      (halted, [bitSym (acceptsCheck (saturate states sys A K) q₀ word)] on `key`,
       finals on `str`, trailer on `cand`) ∧
    Saturation.SatClosed sys (saturate states sys A K)
```

with `K = |states| · (|letters| · 2 ^ |states|)` — the count the **machine** wrote.

The table the rounds leave is only **member-equal** to `Saturation.saturate`'s, so the answer is
carried across by acceptance congruence, not by a table equality: `Saturation.leads_edges_congr`
and `Saturation.accepts_iff_exists_leads_final` give `accepts_edges_congr`, and
`acceptsCheck_edges_congr` turns that into the Boolean equality the machine's answer needs. That is
the whole semantic step, and it is about **acceptance**, not about the obligation DP.

### And the answer decides reachability

```lean
query_reaches … (hroot : NoRootTargets A) (hdenote …) (hdenote' …) :
  ∃ j w' b, j ≤ queryBound … ∧
    RunsTo wProgram j (.fg0, queryFrame states sys A letters (inl c.location) c.stack trailer)
      (halted, [bitSym b] on `key`, finals on `str`, trailer on `cand`) ∧
    (b = true ↔ sys.Reaches tgt c)
```

`Saturation.reaches_iff_acceptsCheck` is the repository's own decision procedure, and its round
bound is *exactly* the count this machine computes, so the premises compose with no slack. The
token the run halts with is `s` precisely when the queried configuration is reachable.

### Computed — a prepared query, decided

| Run | Transitions | Answer |
| --- | --- | --- |
| stack word `[0]`, one declaration, one letter, one rule | 1318 | `s` |
| the **empty** stack word, same query | 935 | `u` |
| the first run with a trailer | 1318 | `s`, trailer back |

The input automaton has **no edges and no final states**, so the first row is an answer only
saturation can give: `acceptsCheck qA (inl 0) [0] = false`, and
`acceptsCheck (saturate qstates qsys qA 2) (inl 0) [0] = true` — the edge `⟨inl 0, 0, ∅⟩` the rule
derives. The second row genuinely rejects: the empty word asks whether the control root is final,
and no round makes it so. Charges: `queryMoveBound 2 1 6 3 = 31`,
`satRoundsBound 2 6 1 100 2 = 260`.

### What the prepared query does not do

1. **Raw-query validation.** `Silmaril.Computability.Pds.Raw` now gives the typed raw boundary.
   `rawQuery` decodes the bit-pair transport and consumes `Encode.decQuery` completely.
   `rawFrame` applies `Checker.valid` and packs the declarations, edge snapshot, rules, letters,
   word, query root, finals and trailer through the same encoders as `queryFrame`. The theorem
   `rawFrame_encQuery` proves exact packing for every valid canonical query, while
   `rawFrame_eq_some_iff` characterizes acceptance and the examples cover malformed and trailing
   input. [The packer](pds-pack.md) has started the physical continuation. From the actual raw
   bits, it writes **every** prepared-frame region onto record stacks and reaches syntax
   success exactly when `rawQuery` succeeds (`Pack.pack_full_run`, `Pack.pack_full_reject`).
   Under `rawFrame`'s validity premise those regions are exactly `rawFrame`'s frame
   (`Pack.pack_full_rawFrame`). The packer then assembles them physically into `queryFrame`
   on one stack (`Pack.pack_assemble`), after normalizing repeated declarations on the machine.
   The validator in front and the hand-off to `wProgram` are joined in
   [the raw solver](pds-raw-solver.md), which proves `Task.rawSolver`. The prepared run continues to assume its packed regions.
2. **Uniform bounds.** Two charges are **assumed**, as hypotheses: `RD` for one round, over every
   table the rounds reach, and `JW` for the word-and-acceptance run, over every table the rounds
   could leave. `roundRuns_of_satRound` and `wordAccepts_of_caps` discharge each for a *given*
   table from caps on that table; a closed form in the query's own size — which is what a
   complexity statement would need — is not proved.
3. **Any complexity-class statement.** The count the machine writes is exponential in the
   declaration count, and so is the charge. No EXPTIME claim follows.

None of 1–3 is built, and nothing claims them.

## What a general round still needs

The generation step covers rules with one target and a one-letter replacement word. The two
missing generalizations are exactly the two recursions of the existing algorithm, and both have
their size invariants already proved in [the obligation DP](../../../Silmaril/Computability/Pds/Obligation/Thms.lean):

1. **Several targets** are the fold above, their operands come from the layer, a whole state's
   entry is one machine run, and a whole **one-letter layer** is one machine run
   (`layer_machine`) whose output is a legal input for the next letter.
2. **Longer replacement words** need that layer run repeated once per letter
   (`Obligation.leadTable`), plus the mask index built from the stored edge records rather than
   supplied. Both are loops around runs that already exist; neither is built.

The step, the fold over it, and the keyed gather that feeds the fold are built, with the
accumulator cap preserved at every step. The drivers that iterate them — per edge, per state,
per letter — are not.

## The handoff this does not perform

The store machine is a separate `FinTM2` from the validator's. Composing them is not a theorem
away; here is exactly what it needs, so the next slice can be scoped honestly:

1. **One stack set.** The validator is over `Stk` (`inp`, `out`, `ctr d`) with alphabet `alph`;
   the store is over `WStk` with alphabet `wAlph`. A combined machine needs `K := Stk ⊕ WStk`
   (or a new `Stk` constructor family), `Γ := Sum.elim alph wAlph`, `Λ := QLbl ⊕ WLbl` and a
   paired state register `St × WSt`.
2. **A generic transport.** A map taking `TM2.Stmt Γ₁ Λ₁ σ₁` to a statement of the combined
   machine, with a step-for-step run simulation. [The list stage](pds-list-stage.md) has the
   label half of this (a label-lifting construction with a run simulation); the stack-set and
   state-register halves are not written. Every operation above is already framed over the
   stacks it does not touch, which is the hypothesis such a transport needs.
3. **A seeding pass.** [`Thms.clReady`](pds-validator.md) leaves the encoding intact on the
   validator's input stack. Turning that into a store means reading the encoded edges with the
   clause topic's traversal and writing one record per edge — a traversal plus a record writer
   (`xfer2`'s shape). Not built.

## What this is, and what it is not

A `Turing.FinTM2` with a mutable table of serialized records, a verified lookup and
append-if-absent, a candidate loop that retains the changed table across operations, a
**generation step** that reads a frozen snapshot of the table and emits a round's candidates for
a rule class, a **binary canonical join** of two stores of alternatives whose accumulator is
capped by `2 ^ states.length`, that join **folded by the machine itself** — `Obligation.joinAll`, with
the cap preserved at every step — a **gather** that reads the fold's operands out of a frozen
positional layer by obligation mask and leaves that layer intact, a **per-state loop** that
turns that into a whole `Obligation.layer` entry — one gather and fold per outgoing edge,
deduplicated into an accumulator the canonical cap holds at `2 ^ |states|` throughout — a
**layer driver** that runs that loop over every declaration and emits one serialized slot each,
in a representation its own output satisfies, a **mask writer** that converts an encoded edge's
obligation tail into the fixed-width mask those runs read — reusing the store's own lookup, one
bit per declaration — a **slot builder** that drives that writer over the frozen edge store, one
matching record at a time, and emits exactly the slot a layer entry run reads, a
**per-declaration driver** that runs that builder over the declaration records themselves —
building each tagged head at runtime from the next record and a reusable copy of the letter, and
emitting the whole `maskSeqSyms` sequence, one slot per declaration in declaration order, with
the frozen store and the records handed back — that producer's finish **routed into the layer run
in the same machine**, so a whole letter is one run from encoded edge records and a previous
serialized layer to the next `LayerOK`/`LayerDen` layer with the frozen edge data reusable, a
**replacement-word driver** that repeats that letter run over a framed encoded word — one layer at
a time, the spent one discarded — proved against `Obligation.leadTable`, a **base layer builder**
that writes the dynamic program's starting table from the declaration records with the same mask
writer, every position of a repeated declaration set, a **canonical-word startup** that skips the
count, turns the letters around on the frame while keeping each letter's own unary order, and
hands the result to that builder — so a whole suffix dynamic program runs from `Encode`'s own word
with nothing Lean-computed supplied — and a **per-rule step** that slices a target's replacement
word out of a canonical `encRule` record by its **own unary count**, keeping the rule's head and
the remainder of the record for a continuation, so one run goes from a raw rule record to that
target's `Obligation.leadTable`, and that run **routed into the target step** — the word driver's
finish dispatched on a mark the slice writes when asked, the gather's identity initialization
bypassed when an accumulator is carried, and a route that digs this target's location out of the
rule's head and duplicates the declaration records — and a **counted target loop** that runs that
step once per unit of a rule record's own target count, carrying the accumulator between
iterations on the store stack and halting on the spent count without reading a target, so **one
whole rule is one `RunsTo`** from its canonical `encRule` record to canonical obligation masks
denoting `Obligation.ruleSets` — the per-rule fold `satCandidates` draws its obligation sets
from — member for member, and a **candidate serializer** that writes those masks out as canonical
`encEdge` records, one a mask: the source tagged as a control state, the symbol popped, the target
list's own count taken by counting the positions the mask selects, and the selected declarations
in declaration order — so one rule's run ends with the round's own candidate store, proved against
`Saturation.satCandidates` itself, and a **counted rule-list driver** that runs a whole system's
rules against one frozen edge store in a single run — the canonical counted encoding in, nothing
between one rule's bytes and the next, each rule's own target count detecting its boundary, each
rule's identity accumulator written on the machine as the declaration records go back, and the
records each rule proposes prepended to an accumulator the frame carries and found again through
the driver's own mark — so **one whole system is one `RunsTo`** to the round's candidate store,
proved to be exactly `Saturation.satCandidates states sys A` member for member, and **one whole
saturation round**: that driver's finish routed through an order-preserving transfer into the
union loop on the same machine, the snapshot frozen throughout generation and then used to
initialize the mutable table, so one `RunsTo` goes from the counted rule list, the declarations
and the snapshot to a duplicate-free edge store denoting exactly `Saturation.satStep`,
explicit polynomial-in-storage transition bounds, and simulation
theorems against the saturation set
model, the obligation DP's own layer entry, and the charged cost model.

**Not** claimed:

1. **Only one rule class generates on the machine.** One target per rule; the **replacement
   word** is now machine-driven, one letter run per letter, proved against
   `Obligation.leadTable`. The mask sequence each letter needs is produced from the frozen edge
   store and the declaration records — no precomputed masks, no Lean-built heads — handed across
   inside the machine, and turned into the next layer. What is still given is the **base layer**
   (serialized, denoting `Obligation.baseTable`), and the word is framed last letter first: the
   pass that turns a canonically encoded word around on the frame is named, not built. The
   several-target recursion is now the **machine's own loop**, over the record's unary target
   count, and its masks are **serialized as the round's candidate edge records**. The base layer,
   the **canonical word's preparation**, the **rule slice**, one target's gather and join from a
   carried accumulator, the **whole per-rule fold** and the **candidate records** are
   machine-built, and so are the **rule list**, the **round**, the **counted iteration** and the
   **count itself**: a whole system's candidates, the table they build, as many rounds as the
   finite-universe bound calls for, and that bound computed on the machine from the declaration
   and letter records, are one run — from prepared canonical regions with no fuel to a saturated
   store. So is the **acceptance decision**, so is its **coupling** to the word run, and so is
   the **whole prepared query**: the saturation's own exit now hands the saturated table to the
   word startup, which turns the canonical word around, builds the base layer, computes the suffix
   table, selects the initial state's slot and decides it — one run, one answer. What remains at
   the boundary is **raw-query integration**: the validator reading those regions out of a query.
2. **A prepared query decided, not a raw one.** The iteration runs exactly
   the rounds its count holds — `Saturation.saturate`, member for member — with the count computed
   on the machine at the finite-universe bound, which makes the result `Saturation.SatClosed`; and
   the acceptance pass decides a suffix-table slot against the machine-written final mask, proved
   equal to `Saturation.acceptsCheck` — and the word run **selects that slot itself**, by the
   canonical encoded initial control tag, so the canonical word, the declarations, the edge store,
   the finals and the tag go to the exact Boolean of `Automaton.Accepts` in one run. What is
   **not** done: reading the prepared regions out of a **raw** query, which is the validator's
   job, and a closed-form bound in the query's size — the round charge `RD` and the word run's
   charge `JW` are assumed uniformly, as hypotheses.
   `Saturation.reaches_iff_acceptsCheck` is the semantic bridge this was all aimed at — for a
   valid query, the tabulated acceptance check on the **fixed point** holds exactly when the
   queried configuration is reachable — and `query_reaches` composes it with the run: the token
   the machine halts with is `s` precisely when the queried configuration is reachable. That is a
   statement about a **prepared** query, under those explicit premises, and it is not a
   complexity-class claim.
3. **No complexity-class statement.** No EXPTIME claim. The bounds are polynomials in the
   *storage handed to an operation*, which is the honest form of the resource argument — a
   saturation's storage is exponential in the input, and nothing above hides that in a Lean
   computation: the machine's work is its transitions.
