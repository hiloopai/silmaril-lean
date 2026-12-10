# Mutable work store and prepared query

[Pushdown reachability solver](README.md) · [Work store guide](../pds-store.md)

These notes follow the stages of the machine construction. A limit recorded at one stage may be
discharged later. See the [raw solver](../pds-raw-solver.md) for validation of raw input and the
end-to-end complexity bound.

[Store and layer operations](#store-and-layer-operations) ·
[Replacement words](#replacement-words) ·
[Rule targets and candidates](#rule-targets-and-candidates) ·
[Saturation rounds](#saturation-rounds) ·
[Acceptance](#acceptance) ·
[Prepared query and limits](#prepared-query-and-limits)

## Store and layer operations

- The saturation table on a machine, with a round's candidates generated from a frozen snapshot:
  a FinTM2 whose store stack holds separator-terminated **token records** — the edge encodings
  the checker already uses, so no unary tally is ever exponential — with a reusable loop layer
  (move, move-onto-two, drop, one record) framed over the stacks it does not touch, a verified
  lookup that restores the table and the key, an append-if-absent that **changes** the table for
  the next operation, a candidate loop that suppresses duplicates, polynomial-in-storage
  transition bounds, a simulation theorem making the retained table the saturation round's edge
  set member for member and the charged cost model's union, a generation step — a prefix match
  on an edge record's head, which **is** `Obligation.edgesFrom`, with the head replaced — that
  emits `satCandidates` for one-target one-letter rules in one linear pass over the frozen
  table, no product or subset enumeration, feeding the candidate loop into a complete machine
  round.

- The machine computes the **canonical join** used by both remaining recursions. It represents
  alternatives as fixed-width declaration masks, takes their union by bitwise OR in one
  lockstep pass and deduplicates the results in an accumulator. Canonicality bounds its size
  by `2 ^ states.length`. A loop carries the accumulator from each operand store to the next
  over a framed sequence, starting from the singleton zero mask and halting at the sequence's
  end. Its result agrees member for member with `Obligation.joinAll`, with the cap preserved
  at every step.

- A **machine gather** that reads those operand stores out of a frozen positional layer — one
  store per declared state, selected by an obligation mask, with the layer put back symbol for
  symbol and the fold stopping at a sequence marker above it — tied to `Obligation.tableLookup`
  and to `Obligation.layer`'s own entry for one edge.

- A **per-state loop** that builds a declared state's whole next-layer entry in one run — one
  gather and fold per outgoing edge of `edgesFrom`, each deduplicated into an accumulator
  whose size canonicality bounds by `2 ^ |states|` at every step, with the frozen layer left intact and
  membership proved against `Obligation.layer` so the entry's order is free.

- A **layer driver** that runs that loop over every declaration in one machine run, emitting one
  serialized slot each (empty slots included) in declaration order, with the input invariant
  stated as pointwise membership (`LayerDen`) and re-established for the output, so one letter's
  layer is a legal input for the next (two successive letters run in the kernel regression).

- A **mask writer** that produces those masks at runtime from an encoded edge's obligation tail
  — splitting the tail into the store a lookup reads and writing one bit per declaration with
  the store's own append-if-absent, tagged indexes kept apart by `encState`'s injectivity and
  duplicate declarations getting equal bits.

- A **slot builder** that drives that writer over the frozen store itself: the generation scan
  matches the complete head, each matching record's tail is converted with the unconsumed tails,
  the table and the slot held in a protected frame, and the run emits exactly
  `storeSyms ((edgeMasks states A q γ).map maskToks)` with the store and declarations returned.

- A **per-declaration driver** that runs that slot builder over the declaration records
  themselves — each tagged head built at runtime from the next record and a reusable copy of the
  encoded letter, the slot run re-entered through a true exit mark that survives the pass
  draining the stack it rides on, and each finished slot filed into a framed accumulator —
  producing exactly `maskSeqSyms (states.map fun q => edgeMasks states A q γ)`, one slot per
  declaration in declaration order with the empty slots included, the frozen store and the
  declaration records handed back, and a polynomial-in-serialized-input transition bound, and
  that producer's true finish **routed into the layer run in the same machine** — the look the
  finished sequence is read at hands it over instead of halting, the transfer counted
  (`2*SP + 2*SQ + SL + SM + 11` transitions, the sequence moved in two passes so its order
  survives) — so **a whole letter is one `RunsTo`** from declaration records, encoded letter,
  frozen edge store and previous serialized layer to the next layer, with `LayerOK`/`LayerDen`
  and the canonical caps re-established, the exact `Obligation.layer` denotation, and the frozen
  edge data left reusable in the frame for the pending letters.

## Replacement words

- A **replacement-word driver** that repeats that letter run over a **framed encoded word** on
  the same machine — the layer each run computes becoming the next run's previous layer and the
  spent one discarded, so one layer is held at a time, the declaration records duplicated from
  the copy handed back, the next letter taken off the word, and the frozen edge store and outer
  frame carried through — reached through two true continuations (the producer's look and the
  layer run's own look), proved as one `RunsTo` from encoded word plus given serialized base
  layer to `LayerOK`/`LayerDen` for `Obligation.leadTable` (base-parametric, with the word
  framed last letter first, the order the dynamic program reads), with `Nodup`, the canonical
  cap and a transition bound counting every transfer.

- A **base layer builder** that writes the dynamic program's starting table on the same machine
  from the declaration records alone — one singleton mask a declaration, written by the **same
  mask writer** the edge masks use (its return parameterized by the mark the frame carries, so
  nothing is duplicated), setting **every** position that holds that tagged state, so repeated
  declarations share an entry and `inl 1` is not confused with `inr 1` — proved to denote
  `Obligation.baseTable` with the cap and duplicate-freedom the word driver needs, quadratic in
  the serialized declarations, and **joined to the word driver in one `RunsTo`**: declaration
  records, frozen encoded edge store and framed word in, `Obligation.leadTable`'s layer out,
  with no base layer, no edge masks and no intermediate layer supplied.

- A **canonical-word startup** that takes `Encode`'s own replacement word — a unary count and
  self-delimiting unary letters — digs the frame down to it, **skips the count** on this
  already-validated input, turns the **letters** around record-wise while keeping each letter's
  own unary token order (one move aside, one write-back above the letters already turned,
  terminator first), lays the result back with two order-preserving passes and hands it to the
  base builder's true entry with the trailer below it never read: so one `RunsTo` goes from a
  canonically encoded word, the declaration records and the frozen edge store to pointwise
  `Obligation.leadTable` with **nothing Lean-computed supplied** — no reverse, no base layer, no
  masks.

## Rule targets and candidates

- A **per-rule step** that takes a canonical `encRule` record (four unary numbers, then the
  first target's replacement word), moves the head aside whole, slices that word out **by its
  own unary count** — the word carries no end mark, so the count is the counter — frames it
  exactly as the word startup reads it with the head and the remainder of the record and of the
  rule store kept below, and runs: one `RunsTo` from a raw rule record, declarations and frozen
  edges to that target's pointwise `Obligation.leadTable`.

- **One target's gather and join on the machine**: the target's location turned into the
  one-element obligation set the **same mask writer** reads (its return parameterized by the
  frame's mark, so nothing is duplicated), that mask made the key a **keyed gather** selects the
  location's entry of its own suffix table with, and the gather's fold joining it into the
  accumulator under the canonical cap — proved as exact membership against the semantic target
  fold (`joinAll … (canon states [inl loc]) (joinStart …)`), with **zero targets returning the
  identity singleton empty set**, a re-entrant exit at the merge the per-state loop uses and an
  explicit residual frame; the loop over the counted target list, the accumulator carried across
  targets and the candidate slice for `satStep_run` are named but not built.

- The **per-rule fold's own semantics** now proved against `Obligation.joinAll` (zero targets
  return the **carried** accumulator, an off-domain location contributes the identity, and a
  **declared** target with an empty suffix entry **annihilates** the fold and stays
  annihilated), the machine fold exercised from a real carried accumulator (two declared targets
  each contributing, an annihilating one, and zero targets) — and both remaining program changes
  now **made**, each as a dispatch that leaves the old run exactly as it was: the gather's
  identity initialization is bypassed when an accumulator is carried (so the fold reads `D`, not
  `D ∪ {∅}`), the word driver's finish reads a mark the rule slice writes only when asked and
  routes the suffix table it computed into the target step instead of halting, and a route digs
  this target's location out of the rule's head and duplicates the declaration records — so
  **one rule target is one `RunsTo`** from a canonical rule record's head and target, the
  declarations, the frozen edges and a nonidentity carried accumulator to the joined
  accumulator, proved as exact membership against `Obligation.joinAll` for that target's **own**
  machine-computed suffix table, with the residual frame holding that table, the records, the
  edges, the rest of the head and the untouched trailer, and a kernel regression where an added
  identity would have produced an extra obligation set.

- A **counted target loop** that runs that step once per unit of a rule record's **own** unary
  target count — the accumulator carried between iterations on the **store stack**, because no
  scratch stack survives a word driver's passes and the route cannot reach a fixed frame depth
  past a counted word, so the **slice** (the one pass that never touches the store stack) writes
  it into the frame below the continuation's mark where the route finds it — the spent suffix
  table dropped each turn, the declaration records duplicated for the next one, and the count
  spent halting **without reading a target**: so **one whole rule is one `RunsTo`** from its
  canonical `encRule` record, the declarations, the frozen edges and the serialized identity
  accumulator to canonical obligation masks denoting `Obligation.ruleSets` member for member —
  the per-rule fold `Saturation.satCandidates` draws its obligation sets from, with
  `ruleSets_mem_satCandidates` naming each one's edge in the round itself — proved by induction
  on an **arbitrary** carried accumulator and an arbitrary suffix of the target list, with the
  canonical `2 ^ |states|` cap, duplicate-freedom, actual transitions counting every frame
  transfer, and the record handed back with its count exhausted and the next rule's bytes
  untouched (kernel regressions: two targets each contributing, a declared target whose entry is
  empty annihilating the fold, zero targets returning the identity, and a preserved trailer).

- A **candidate serializer** on that loop's own true exit — the halt dispatched on a mark at the
  head of what follows the record, so a rule's own halting run is unchanged — which writes one
  canonical `Encode.encEdge` record per mask of the fold: the source tagged as a control state,
  the symbol the rule pops, the target list's **own unary count taken by counting the positions
  the mask selects** as it is walked against the declaration records (which are copied back as
  it goes, so the frame is restored exactly and the next mask reads the same records), and those
  declarations' encodings in declaration order — proved to be exactly the rule's slice of the
  round's candidates,
  `e ∈ cands ↔ ∃ T ∈ Obligation.ruleSets states A r, e = ⟨inl r.source, r.pop, T⟩`, and against
  `Saturation.satCandidates` **itself** for the one-rule system, with canonical targets from the
  duplicate-free declarations, the `2 ^ |states|` cap, a transition and size bound, and the
  frozen edge store and next-rule trailer preserved (kernel regressions: multiple masks, the
  **empty obligation set as one record** against an **annihilated fold as none**, mixed tags at
  the same index, and a preserved trailer).

- A **counted rule-list driver** that runs every rule of a system against **one** frozen edge
  store in a single run — from the canonical counted encoding (`encListWith encRule`: the count,
  then the rules' own records, with **nothing** between one rule's bytes and the next), the halt
  dispatch flipped so that the halt mark, or the end of the frame, halts a rule's loop as before
  while anything else — including the next rule's first byte — asks for its candidate records,
  each rule's own target count detecting its boundary, each rule's identity accumulator written
  **on the machine** as the declaration records go back (one clear bit a record, exactly
  `Obligation.joinStart` serialized), and the records each rule proposes prepended to an
  accumulator the frame carries, found again through the driver's own mark without the remaining
  rules' length ever being known — so **one whole system is one `RunsTo`** to the round's
  candidate store, proved to be exactly `Saturation.satCandidates states sys A` member for
  member with canonical obligation lists, explicit per-turn and whole-list transition bounds and
  a size cap, and the declarations, the frozen table, the list's exhausted count and the trailer
  handed back (kernel regressions: an empty list, two rules whose outputs both matter, duplicate
  candidate edges across rules kept, and a preserved trailer).

## Saturation rounds

- **One whole saturation round**, closed on the same machine: the driver's entry keeps a second
  copy of the counted rule list below everything it touches (so a round that consumes the list
  leaves a canonically encoded one behind, with no fresh copy supplied), the finish is
  dispatched on the round's own mark, and an **order-preserving transfer** — eleven passes,
  every one counted — drops the spent count's terminator, turns the kept list around below the
  mark where the next round reads it, hands the declarations back, writes the union loop's own
  stop mark so the declarations, the kept list and the trailer survive the round, lays the
  candidate records above it **in order** (record for record and token for token) and lays the
  **snapshot frozen throughout generation** on the store stack, where it initializes the round's
  mutable table — so one `RunsTo` goes from the canonical counted system rule list, the
  declarations and the edge snapshot to a **duplicate-free** edge store denoting exactly
  `Saturation.satStep` member for member (via `driver_insertAll_satStep` and `insertAll_nodup`),
  charged at `ruleListSetupBound + ruleListLoopBound + roundTransferBound + unionBound`, with
  the exit reusable for bounded iteration: the new table on the store stack and, in the frame,
  the declarations, the kept list and the trailer — the next round's entry with only the table
  region missing (kernel regressions: an empty list leaving the snapshot as the table, duplicate
  candidates already present inserted once, a genuinely new edge taking the table from six edges
  to seven, a preserved trailer, and a rule whose fourth candidate appears only once the round's
  own new edge is in the table — what the frozen snapshot costs, and what a second round is
  for).

- **The bounded iteration itself**: `.over`'s dispatch gains the iteration's mark, so the union
  loop's exit routes back to a counted turn that parks the declarations and the one kept rule
  list, drops the round's mark, reads **one unit of a carried count** at runtime, and either
  moves the round's table from the store stack back **into** the frame in order — the round
  entry again, with the store stack empty — or hands the frame back and halts with the last
  table on the store stack; so one `RunsTo` runs **exactly** as many rounds as the count holds,
  each against the table the previous one left, proved to denote
  `Saturation.saturate states sys A k` member for member, duplicate-free and inside a
  **uniform** intermediate-record bound, with a per-round charge assumed uniformly (`roundRuns`,
  discharged from the round theorem by `roundRuns_of_satRound`) and the whole loop charged at
  `K · (dig + rebuild + round + dispatch) + (dig + stop)`.

- The semantic input is that a round reads its table **only through membership**
  (`Saturation.leads_edges_congr`, `satCandidates_mem_congr`, `satStep_mem_congr`,
  `saturate_mem_congr`, `saturate_add`, `saturate_succ_shift`), which is what lets a machine
  whose table is member-equal to `satStep`'s keep iterating, and a valid fixed sufficient count
  needs no stability test: at the repo's own finite-universe round bound
  `|states| · (|letters| · 2 ^ |states|)`, `satIter_satClosed` has the machine's table denote a
  **`Saturation.SatClosed`** automaton member for member (`satIter_fixed` is the general
  conditional form) (kernel regressions: zero fuel leaving the input table, one round, and two
  rounds producing the **delayed** edge that the first round's frozen snapshot must not see,
  plus a preserved trailer).

- **The count itself, computed on the machine**: three new passes (`tally`, which reads a number
  off a framed store one `u` per record; `dbl`, which writes a unary number twice over; `tick`,
  which spends one unit of a counter) drive three counted loops — one doubling a declaration
  (`2 ^ |states|`), one copy of that a letter, one copy of **that** a declaration — so the
  machine writes `|states| · (|letters| · 2 ^ |states|)`, the repo's own finite-universe round
  bound, with **both factors read off the canonical declaration and letter records** and nothing
  exponential supplied.

- The generator then builds the saturation loop's own entry (letters handed back below
  everything the rounds touch, the count with its terminator where the loop reads it, the
  snapshot on the store stack) so `satQuery_machine` is **one `RunsTo` from the prepared
  canonical query regions with no fuel to a saturated edge store** — `Saturation.saturate` at
  that bound, member for member, `Saturation.SatClosed`, duplicate-free — charged pass by pass
  in terms of the input regions' lengths (and exponential in the declaration count, as the count
  it writes is) (kernel regressions: an empty letter factor and an empty declaration factor each
  giving count zero and no round, a nontrivial factor giving count two and a two-round
  saturation of an empty table, and a preserved trailer); the letter scope is a canonical
  counted letter region in the **prepared** frame.

## Acceptance

- **The acceptance decision**: the mask writer's return gains the acceptance mark, so the
  **final mask is written by the machine** from the final-state declarations (no Lean-computed
  mask, final mask or answer), and a lockstep pass walks one obligation set of the initial
  state's entry against it one declaration at a time — a set bit the final mask does not carry
  clears the flag, a record's separator with the flag still set accepts, the entry's own end
  rejects, and the empty obligation set accepts because it demands nothing — halting with the
  answer as a token on the key stack, the final-state declarations and the trailer preserved,
  charged `acceptBound`; proved equal to the repository's own semantics (`accepts_machine` →
  `Saturation.acceptsCheck` → `Automaton.Accepts`) through three new semantic lemmas
  (`accepts_iff_exists_leads_final`, `leads_mem_states`, with `mem_leadSetsDp_iff` and
  `mem_canon_iff_of_subset` carrying the DP's canonicalization), with `layerDen_mem` as the
  **exact interface** to `word_leadTable`'s layer: the entry it decides is that layer's slot
  (kernel regressions: accept, reject, the empty obligation set against no entry at all, the
  empty word, a preserved trailer, and a query the unsaturated table rejects and the
  **saturated** one accepts — `lA2` reading `1` from `inl 1` versus the table one round of
  `⟨[lrP]⟩` leaves).

- **The word run coupled to that decision**: the word driver's finish gains the coupling's mark
  and routes to a setup that drops the frozen edge store, lays the canonical **encoded initial
  control tag** on the store stack where the mask writer reads its target and the whole suffix
  table back on the frame above a second copy of the declaration records, the finals and the
  trailer — so the **same mask writer** produces the tag's one-state mask against the
  declaration records, which makes the selection keyed **by a record, not by an index** (`inl 1`
  and `inr 1` are told apart), and a selection scan walks the layer with that mask on the key
  stack, one bit a store, keeping the store a set bit names in order and dropping the rest,
  stopping where the mask runs out — which, one bit a declaration and one store a declaration,
  is exactly where the layer ends — then hands the surviving store, the finals and the
  declarations over as the acceptance pass's **own** entry: so `couple_run` is one `RunsTo` from
  the word driver's exit to the answer, and `wordAccept_machine` is **one bounded `RunsTo` from
  the canonical initial stack word, the declarations, the edge store, the finals and the initial
  control tag to the exact Boolean of `Automaton.Accepts`**, with the trailer untouched, no
  precomputed slot index, slot contents or mask anywhere, and the selection's semantics proved
  by `selectStores_maskFor_single` — a duplicate-free declaration list makes one declaration's
  mask select exactly the store `LayerDen` pairs it with, which is what `layerDen_mem` turns
  into the decision's hypothesis (kernel regressions: a **non-first** slot and the first slot of
  the same layer giving opposite answers, two declarations at the **same index** with different
  tags giving opposite answers, the empty word against the base layer, and accept versus reject
  on the same automaton — `lA2`'s real table for `1` versus the saturated one's).

## Prepared query and limits

- **The whole prepared query, end to end**: the query's own regions — the canonically encoded
  stack word, the coupling's mark, the encoded initial control tag, the final-state declarations
  and the trailer — ride below the fuel generator's frame with the **query's mark** at their
  head, untouched by the fuel pass and by every round, and two dispatches that cost **no
  transition** (each nested inside a statement the machine already executes) make the join: the
  generator takes that mark off the trailer and writes it back **above** the letter records,
  next to the count's own terminator, and the iteration's stop reads it there and hands the
  saturated table and the query's regions to a transfer instead of halting — with no mark, the
  symbol goes back and the machine halts exactly as before, so every previously frozen count is
  unchanged — and the transfer drops the spent rule list and the letter records, moves the
  **actual saturated table** off the store stack into the word driver's own edge region and lays
  the declaration records down twice, which is the word startup's own entry, so
  `canonWord_accept` turns the canonical word around (`wordPrep_run`), builds the base layer
  from the declaration records (`base_machine`), computes the suffix table, selects the initial
  state's slot by the tag and decides it.

- The iteration's loop is restated without its finish (`satIter_rounds`) so the halt and the
  handoff share it, and `query_machine` is **one bounded `RunsTo`** from the prepared canonical
  query regions — no fuel, no pre-saturated table, no base layer, no reversed word, no slot, no
  masks, no answer — to the exact Boolean `Saturation.acceptsCheck` gives for the **saturated**
  automaton, plus `Saturation.SatClosed`, with the finals and the trailer handed back.

- The answer is carried from the machine's table to the saturation's by **acceptance
  congruence** (`Saturation.leads_edges_congr` and `accepts_iff_exists_leads_final` give
  `accepts_edges_congr`, and `acceptsCheck_edges_congr` the Boolean equality), since the
  machine's table is only member-equal to `Saturation.saturate`'s.

- `query_reaches` composes that with the repository's own decision procedure
  `Saturation.reaches_iff_acceptsCheck`, whose round bound is **exactly** the count the machine
  computes, so the token the run halts with is `s` precisely when the queried configuration is
  reachable (kernel regressions: a prepared query whose answer **only saturation can give** — an
  input automaton with no edges and no finals, one rule deriving `⟨inl 0, 0, ∅⟩`, the one-letter
  stack word accepted in 1318 transitions where the input automaton accepts nothing — an actual
  **rejecting** run (the empty stack word, 935), and a preserved trailer).

- Raw-query validation, closed-form uniform bounds for the round and word charges (both assumed
  as hypotheses, discharged per table by `roundRuns_of_satRound` and `wordAccepts_of_caps`) and
  any EXPTIME claim are named but not built.
