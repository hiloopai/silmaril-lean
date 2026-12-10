# Saturation for alternating pushdown systems

The reachability sets of an [alternating pushdown system](alternating-pushdown-systems.md)
are regular in the stack, and the standard way to compute them is to represent a set of
configurations by an alternating word automaton over the stack alphabet whose states include
the system's control locations — a *P-automaton* — and then **saturate** it: keep adding
transitions until no rule of the system yields a new one. The construction is Bouajjani,
Esparza and Maler (*Reachability Analysis of Pushdown Automata: Application to
Model-Checking*, CONCUR 1997, LNCS 1243, 135–150), in the alternating form used by Cachat
(*Symbolic Strategy Synthesis for Games on Pushdown Graphs*, ICALP 2002).

[`Saturation.Defs`](../../../Silmaril/Computability/Pds/Saturation/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Saturation/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Saturation/Examples.lean)

This topic builds the automaton, its semantics, an executable saturation round with its
termination and size bounds, **both** correctness directions, and the executable decision
procedure they give. **No complexity claim is made anywhere**, and in particular the round
bound is not a time bound: the runtime accounting that is still missing is listed at the
end.

## The automaton

An `Edge` is `q --γ--> T`: from `q`, reading `γ`, *every* state of the obligation set `T`
must accept the rest. Obligation sets are `List`s and every statement about them is by
membership, so duplicates and order never matter (`acceptsAll_congr`). `Automaton.Accepts`
is finite-word acceptance — the empty word from a final state, and `γ :: w` from `q` when
some edge out of `q` reading `γ` has all its obligations accept `w` — as an inductive
predicate, so an acceptance is a finite tree.

**Empty obligation sets are explicit.** `Automaton.accepts_of_targets_nil`: an edge with
`targets = []` accepts whatever follows, because the obligation is vacuous. This is the
automaton-side counterpart of the system's rule `⟨p, γ⟩ ↪ ∅`, and the round below produces
exactly such an edge from exactly such a rule
(`mem_satCandidates_of_targets_nil`) — so the two vacuous cases line up rather than
needing a side condition.

## Prefix composition

`Automaton.Leads A q w T` is `q --w--> T`: reading the word `w` from `q` leaves exactly the
obligations `T`. It is defined mutually with `LeadsEach`, which pairs one obligation set with
each state of a list. `leadsEach_iff_forall₂` identifies `LeadsEach` with `List.Forall₂`;
the mutual definition exists only because Lean rejects an inductive nested inside
`List.Forall₂` ("nested inductive datatypes parameters cannot contain local variables"), and
`LeadsEach` is that nesting unrolled. The mutual form costs nothing but the inability to use
the `induction` tactic on these two relations, so every proof here recurses on the **word**
or on a **list** instead, with `cases` for inversion.

Two theorems make `Leads` the prefix composition of the automaton, and they are what the
saturation rule is phrased against:

- `Automaton.accepts_append_of_leads` — **composition**: `q --w--> T` and all of `T`
  accepting `v` give `q` accepting `w ++ v`;
- `Automaton.exists_leads_of_accepts_append` — **factoring**: `q` accepting `w ++ v` gives
  some `T` with `q --w--> T` and all of `T` accepting `v`.

Both are constructive: the assembly of one obligation set per target
(`exists_parts`) is an induction on the target list, with no choice principle.

`leadSets A q w` **computes** all the `T` with `q --w--> T`, by recursion on the word using
`List.sections` for the choice of one obligation set per target, and `mem_leadSets_iff`
proves it computes `Leads` exactly — in both directions.

## The executable round

`satCandidates states s A` is what one round proposes: for every rule
`⟨p, γ⟩ ↪ {⟨p₁,w₁⟩, …, ⟨pₙ,wₙ⟩}` and every choice of obligation sets `Tᵢ` with
`pᵢ --wᵢ--> Tᵢ`, the edge `p --γ--> T₁ ∪ … ∪ Tₙ`. That is the saturation rule.
`mem_satCandidates_iff` characterizes membership exactly, so the executable round and the
rule agree. `satStep` unions the proposals into the edge list and `saturate … n` iterates
it `n` times.

Obligation sets are canonicalized by `canon states`, which filters the ambient state list.
That keeps membership (`mem_canon_iff_of_subset`) and makes every obligation set a **sublist**
of `states`, which is what puts the edges inside the finite candidate universe.

- `length_candidateEdges`: the candidate universe has exactly
  `|states| · |letters| · 2 ^ |states|` edges.
- `length_edges_le`, `length_edges_saturate_le`: **the edge bound** — every round's edge
  list is nodup and inside the universe, so no longer than that.
- `exists_satClosed_saturate`: **the round bound** — within
  `|states| · |letters| · 2 ^ |states|` rounds a round adds nothing, so the automaton is
  saturated. The argument is the obvious one made precise: the edge list grows strictly at
  every round that adds anything (`length_lt_of_mem_not_mem`) and is bounded, so it must
  stop.
- `satClosed_of_satStep_subset`: the bridge from the executable round to the specification
  — a round that adds nothing yields `SatClosed`, the property the correctness theorem is
  stated for.

`SatClosed` asks for the saturated edge **up to the membership of its obligation set**,
which is what lets `canon` canonicalize freely; acceptance only ever reads obligation sets
by membership, so this is not a weakening.

## Both correctness directions

```
theorem accepts_of_reaches (hclosed : SatClosed s A)
    (hedges : ∀ e ∈ A₀.edges, e ∈ A.edges) (hfinal : ∀ q ∈ A₀.final, q ∈ A.final)
    (htarget : ∀ c, tgt c → configSet A₀ c) (h : s.Reaches tgt c) : configSet A c
```

**Completeness**: everything from which the system reaches the target set is accepted by a
saturated automaton. Induction on the reachability AND-tree. At a leaf the configuration is
in the target set, so the input automaton accepts it and monotonicity carries that over. At
a rule node the induction hypothesis gives acceptance of each `wᵢ ++ rest` from `pᵢ`;
factoring turns each into `pᵢ --wᵢ--> Tᵢ` with all of `Tᵢ` accepting `rest`; `SatClosed`
then supplies the edge `p --γ--> ⋃Tᵢ`, and that edge accepts `γ :: rest`. The empty-rule
case needs nothing special: the union of no obligation sets is empty, and an empty
obligation set accepts anything.

```
theorem reaches_of_accepts (hroot : NoRootTargets A₀) (hdenote : ∀ c, configSet A₀ c → tgt c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters) (hsource …) (hpop …) (hroots …)
    (n : Nat) (h : configSet (saturate states s A₀ n) c) : s.Reaches tgt c
```

**Soundness**: everything a round accepts does reach the target set. The proof carries **no
index on the age of an edge**. Instead it fixes a semantic interpretation of the automaton's
states,

```
Interp (Sum.inl p) w = s.Reaches tgt ⟨p, w⟩          -- a control root
Interp (Sum.inr x) w = A₀.Accepts (Sum.inr x) w      -- an auxiliary state
```

and calls an edge `q --γ--> T` **locally valid** when `(∀ t ∈ T, Interp t rest) →
Interp q (γ :: rest)` for every `rest` (`EdgeValid`). Then:

- `interp_of_accepts` — acceptance transfers to the interpretation, by a plain induction on
  the acceptance tree: a leaf uses the final-state case, a node uses local validity of the
  edge it took. Because `Automaton.Accepts` is a single inductive this is the `induction`
  tactic, with nothing to measure.
- `edgeValid_base`, `interp_final_base` — **the initial edges and finals are valid**. This is
  exactly where `NoRootTargets` is used: every obligation of an initial edge is an auxiliary
  state, where the interpretation *is* acceptance by `A₀`, so the obligations rebuild an
  `A₀` acceptance; and `hdenote` turns that acceptance into target membership, hence into
  `Reaches` by `leaf`, at a root. The final-state base case is the same argument at the
  empty word.
- `interp_of_leads` — **validity composes along `Leads`**, by induction on the word with the
  per-target obligation sets taken from `LeadsEach`, exactly mirroring
  `accepts_append_of_leads`.
- `edgeValid_satStep` — **a round preserves validity**. An old edge is valid by hypothesis. A
  newly added root edge `p --γ--> canon(⋃Tᵢ)` is valid because each `pᵢ --wᵢ--> Tᵢ` of the
  previous round composes to `Interp (Sum.inl pᵢ) (wᵢ ++ rest)`, which is exactly the
  obligation `System.Reaches.rule` needs of each replacement word, so one `Reaches` step
  concludes. With `r.targets = []` the obligation set is empty and the step has nothing to
  discharge.
- `edgeValid_saturate` — induction on rounds.

So soundness needs `NoRootTargets A₀` on the **input** automaton only, which is where the
construction puts it; it is not needed, and is not true, of the output.

## The decision procedure

`acceptsCheck` is the executable acceptance check and `acceptsCheck_eq_true_iff` proves it
decides `Automaton.Accepts`. A round that adds nothing is a **literal** fixed point
(`satStep_eq_self`, because `List.union` is a no-op on elements already present), so
`saturate_eq_of_stable` makes every later round equal to it and
`satClosed_saturate_of_le` upgrades the round bound from "some round" to "every round at or
past the candidate count". Putting the three together:

```
theorem reaches_iff_acceptsCheck (hnodup) (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c) (hdenote' : ∀ c, tgt c → configSet A₀ c)
    (hA) (hsource) (hpop) (hroots)
    (hn : |states| · |letters| · 2 ^ |states| ≤ n) :
    acceptsCheck (saturate states s A₀ n) (Sum.inl c.location) c.stack = true
      ↔ s.Reaches tgt c
```

— a `Bool` with a proved `iff`, under the finite regular-target hypotheses: the input
automaton denotes the target set **exactly** (both `hdenote` and `hdenote'`), has no edge
into a control root, has distinct edges drawn from the candidates, and the state and letter
lists cover the system.

`Examples` runs it on a one-rule system: the round and the fixed point are checked by
`decide`, `reaches_of_check` concludes reachability **from a computation** rather than from
an exhibited run, and `not_reaches_of_check` concludes non-reachability the same way.

## The APDA reduction's target set: now compiled

**This is built**, in [the decision bridge](apda-decision-bridge.md): the target set of the
fixed-word reduction is compiled to a target automaton for all three full-input acceptance
modes, every hypothesis below is discharged, and the result is an executable decision of
alternating pushdown acceptance on a supplied word. It needed one addition to this topic —
the `_dom` variants, which ask the denotation only at the roots the construction looks at,
because the target set is unbounded in the control locations. The rest of this section
records what the compilation had to satisfy.

## What the compilation had to satisfy

[The reduction](alternating-pushdown-systems.md) produces a system over control locations
`Q × Nat` and the predicate

```
target m w accept c = accept (machineConfig w c) ∨ (⟨c.location.1, []⟩ ∈ m.universal)
```

To feed that to the procedure above it must be presented as an automaton `A₀` over
`(Q × Nat) ⊕ X` satisfying every hypothesis. **That compilation does not exist yet.** What
each hypothesis asks of it:

- `hdenote` and `hdenote'` — `A₀` must denote `target m w accept` **exactly**, in both
  directions. The two disjuncts have to be combined, and the second is a condition on the
  location alone with no constraint on the stack.
- `NoRootTargets A₀` — no edge of `A₀` into a root `Sum.inl (q, i)`.
- `hA`, `hsource`, `hpop`, `hroots` — a `states` list containing every root the rules use
  and every state the edges mention, a `letters` list containing every popped symbol, and
  `A₀`'s edges nodup and inside `candidateEdges states letters`.

How hard each case is:

- **Empty-stack acceptance** (`Config.EmptyStack`, the condition the grammar bridge uses) is
  easy: the target configurations are `⟨(q, i), ε⟩` with `w.drop i = []`, so `A₀` has **no
  edges** and `final` the list of those roots. `NoRootTargets` and the candidate conditions
  hold trivially, and the denotation is exact because an edgeless automaton accepts only the
  empty word.
- **Final-state acceptance** (`Config.FinalState F`, any stack) needs an auxiliary state
  that accepts every word: `⊤ ∈ final` with an edge `⊤ --γ--> [⊤]` for each `γ` in
  `letters`, and an edge `(q, i) --γ--> [⊤]` for each accepting root and each `γ`.
  `NoRootTargets` still holds, since every obligation is `Sum.inr ⊤`. This needs the stack
  alphabet enumerated, which the reduction has as `letters`.
- **The empty-group disjunct** of `target` is again a condition on the location alone, so it
  joins the final-state shape: those roots get the accept-everything edges too, and go into
  `final`.

All three are built and their exact denotation at the in-scope roots is proved, in
[the decision bridge](apda-decision-bridge.md).

## What is not claimed, and what a complexity statement would still need

No statement in this topic is about time, space or any complexity class. There is now a
decision *procedure*, which makes it more important to say what it is not:

- **This topic is now the specification, not what runs.** The enumeration is replaced in
  [the obligation-set dynamic program](pds-obligation-table.md) and wired in end to end by
  [the fast solver](pds-fast-solver.md), which iterates the optimized round with an early
  stop and evaluates acceptance as one Boolean per state per stack suffix. Everything proved
  here still holds and is what the optimized path is proved against; `leadSets`,
  `satStep`, `saturate` and `acceptsCheck` are no longer on the executable path of
  [the decision](apda-decision-bridge.md). What follows describes this topic's own
  implementation, and the fast solver is **also** uncosted — see its own page.
- `satClosed_saturate_of_le` bounds the **number of rounds**. It says nothing about the work
  inside a round — a round here calls `leadSets`, which is itself an exponential search over
  the choices of one obligation set per target, and that enumeration is nowhere analysed.
- The bounds count **list elements**, not bits. The encoding of a system, an automaton and a
  configuration is not fixed, and `|states|`, `|letters|` and the rule sizes are not related
  to the length of any input word.
- There is **no charged machine semantics**. Nothing connects `satStep`, `saturate`,
  `leadSets` or `acceptsCheck` to `Silmaril.Computability.Complexity`, to the clocked TM2
  programs of `UniformHaltingClock`, or to any cost model at all. `reaches_iff_acceptsCheck`
  is a `Bool` with a proved `iff`, which is decidability in the logical sense and nothing
  more.

So the chain that would be needed for an EXPTIME statement is still: the pop-one and
bottom-marker normalizations of [the reduction](alternating-pushdown-systems.md); the target
automaton compilation named above; a cost accounting for a round scan, for the
canonicalizations and for the final-membership dynamic program of
[the fast solver](pds-fast-solver.md); an encoding with a size measure; and a simulation of
the whole thing by a charged machine. **Each is outstanding**, and the round bound here is one small input to the
third of them.

## Kept separate

The conjunctive and synchronized correspondence stays in
[conjunctive grammars](conjunctive-grammar.md), the pushdown-to-grammar reverse in
[the pushdown topic](pushdown.md), and the state-partitioned alternating automaton in
[the alternating topic](pushdown-alternating.md). Nothing here touches any of them.
