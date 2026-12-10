# Pushdown automata and the grammar bridge

A nondeterministic *generalized* pushdown automaton has a finite control, a one-way
read-only input head and a stack. One transition names a source state, an optional input
symbol, a stack prefix to consume, a target state and a stack prefix to produce; both
stack words are arbitrary, so one step replaces a multi-symbol top of stack by another.
A transition with no input symbol is an ε-move. This is the generalized pushdown automaton
of Hopcroft and Ullman (*Introduction to Automata Theory, Languages, and Computation*,
Addison-Wesley, 1979, Chapter 5) and of Autebert, Berstel and Boasson (*Context-Free
Languages and Pushdown Automata*, in Rozenberg and Salomaa, eds., *Handbook of Formal
Languages*, Volume 1, Springer, 1997, Section 2).

[`Pushdown.Defs`](../../../Silmaril/Computability/Pushdown/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pushdown/Thms.lean) ·
[`Grammar.Defs`](../../../Silmaril/Computability/Pushdown/Grammar/Defs.lean) ·
[`Grammar.Thms`](../../../Silmaril/Computability/Pushdown/Grammar/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pushdown/Examples.lean)

## Why a new model

Neither Mathlib nor CSLib carries a pushdown model. Mathlib has `DFA`, `NFA`, `εNFA`,
`RegularExpression` and `ContextFreeGrammar`, with no automaton on the context-free side.
CSLib has [`Cslib.Computability.Automata`](https://github.com/leanprover/downstream-lean4/tree/569134c2fc750d92baa85d50cd925a7e20a93dd2/cslib/Cslib/Computability/Automata)
(`DA`, `NA`, `EpsilonNA`, two-way nondeterministic automata, transducers, the acceptor
interface) and `Cslib.Computability.Machines.Turing`, with nothing between the two. So the
automaton is defined here — but the *grammars* and *languages* it is related to are
Mathlib's `ContextFreeGrammar` and `Language`, not a private notion of either. The bridge
theorem is an equation between a machine defined here and `ContextFreeGrammar.language`
as Mathlib defines it.

## Conventions

These hold of every statement in the topic and are stated once in
[`Defs`](../../../Silmaril/Computability/Pushdown/Defs.lean).

**Input head.** A `Config` holds the *unread suffix* `input`. The head sits on its first
letter; after `k` letter-reading steps the configuration holds `w.drop k`. One transition
relates the two configurations by `c.input = t.read.toList ++ c'.input`, so `read = none`
is an ε-move that leaves the head alone and `read = some a` advances it over exactly one
`a`. Nothing can inspect letters already read, re-read a letter, or look past the head:
the head is one-way and read-only.

**Stack.** The stack is a list with its **top at the head**. A step applies exactly when
`c.stack = t.pop ++ rest`, and then `c'.stack = t.push ++ rest`. An empty `pop` pushes
without consuming, and applies to the empty stack as well; an empty `push` consumes
without producing. There is no distinguished bottom-of-stack marker: `Machine.initialStack`
is an arbitrary word, and a construction that wants a marker pushes one.

**Acceptance.** A word is accepted when **the whole word is read** — `c.input = []`, the
head past the last letter — in a configuration meeting the final condition.
`Config.FinalConfig F S` is the general condition (word read, state in `F`, stack in `S`);
`Config.FinalState`, `Config.EmptyStack` and `Config.FinalStateEmptyStack` are the three
standard instances and `Thms` proves they *are* instances
(`Config.emptyStack_eq_finalConfig` and the other two), so there is one convention and not
four. A run that reads a prefix only, or reaches a final state with input left, does not
accept: there is no prefix or partial acceptance here. Acceptance is "some reachable
configuration is final", not "the machine halts in a final configuration": with an empty
`pop` permitted, a machine can keep stepping after emptying its stack and
`languageByEmptyStack` accepts it anyway. The two readings coincide whenever every
transition pops something, which includes `ofRules`; the distinction matters for the
bottom-marker construction named under *What is not proved*.

**Nondeterminism.** `Machine.AcceptsWith` is existential over runs: `w` is accepted when
*some* run ends final. No run need exist for every word, no run need be maximal, and
divergence is not observed. Acceptance by empty stack and acceptance by final state are
*not* proved equivalent here (see *What is not proved*).

**Finite control.** A `Machine` carries a finite `List` of transitions, while `Q` and `Γ`
may be any types. `Machine.state_mem_controlStates_of_initial` and
`Machine.stack_subset_stackSymbols_of_initial` bound the states a run visits and the stack
symbols it holds by two lists computed from the machine, which is the precise sense in
which the control is finite.

## Finite witnesses

A run is a finite list of transitions.
`Transition.apply?` is the executable one-step action and
`Transition.apply?_eq_some_iff` proves it is exactly `Transition.Applies`; `replay` runs a
list; `Machine.reaches_iff_exists_witness` proves

```
m.Reaches c c' ↔ ∃ ts, m.IsWitness ts ∧ replay ts c = some c'
```

so reachability *is* the existence of a witness list of the machine's own transitions.
`Machine.acceptsWith` is the Boolean check of a candidate witness, and
`Machine.mem_languageWith_iff_exists_witness` proves it characterizes the accepted words;
`Machine.languageByEmptyStack_eq_check` and
`Machine.mem_languageByEmptyStack_iff_exists_witness` give the same equivalence for
empty-stack acceptance, the condition the grammar bridge uses. A concrete acceptance is
therefore a finite object that is exhibited and checked by computation, with no proof
search and no `native_decide`.

The equivalence puts no bound on the witness, so it is not a decision procedure: a *failed*
check of one witness says nothing about the word. No non-membership is derivable from
anything in this topic.

`Machine.Reaches.frame` is the other reusable fact about runs: a run is unchanged by input
left unread after the word it reads and by stack left below the prefix it uses, which lets
a run on a stack segment be reused inside a larger stack. It is stated for later
constructions — the grammar bridge below does **not** use it, building its runs directly
by induction on the stack.

## The grammar bridge

[`Grammar.Defs`](../../../Silmaril/Computability/Pushdown/Grammar/Defs.lean) is the top-down
construction (Hopcroft and Ullman, Theorem 5.3). `ofRules initial rules alphabet` has
**one** control state — so it uses no finite control at all — keeps a sentential form on
its stack with `Symbol T N` as the stack alphabet, and accepts by empty stack:

- `ruleTransition r` is the ε-move that pops `r.input` and pushes `r.output`;
- `matchTransition a` reads one `a` and pops `Symbol.terminal a`;
- the initial stack is `[Symbol.nonterminal initial]`.

It is a computable definition over plain lists, so a concrete grammar gives a machine that
runs. `ofGrammar g` is the canonical reading of a Mathlib `ContextFreeGrammar`, with
`g.rules.toList` and `grammarTerminals g`; it is noncomputable only because
`Finset.toList` is.

The theorem, in [`Grammar.Thms`](../../../Silmaril/Computability/Pushdown/Grammar/Thms.lean):

```
theorem languageByEmptyStack_ofRules
    (hforward : ∀ r ∈ rules, r ∈ g.rules) (hbackward : ∀ r ∈ g.rules, r ∈ rules)
    (halphabet : ∀ a ∈ ruleTerminals rules, a ∈ alphabet) :
    (ofRules g.initial rules alphabet).languageByEmptyStack = g.language
```

with `languageByEmptyStack_ofGrammar g` as the `Finset.toList` instance and
`exists_ofRules_languageByEmptyStack_eq` for an arbitrary
`Language.IsContextFree`. Both inclusions are proved; neither direction is assumed:

- **Forward** (`derives_of_reaches`): a run that reads all its input and empties the stack
  derives the word it read from the sentential form it started on. Each rule ε-move is one
  `ContextFreeGrammar.Produces` step at the top of the stack, and each matching step is
  `Derives.append_left` on one terminal.
- **Backward** (`reaches_nil_of_derivesIn`): a derivation of `w` from `β` is a run that
  reads `w` with `β` on the stack and empties it. The recursion is on the number of
  derivation steps, with an inner recursion on the stack — applying a rule consumes a
  derivation step, matching a terminal shortens the stack — because the stack grows while
  the derivation shrinks.

Three pieces of grammar theory the backward direction needs, which Mathlib does not carry
and which are stated for reuse:

- `DerivesIn g u v n` — `ContextFreeGrammar.Derives` with its step count, with
  `derivesIn_iff` the equivalence, `DerivesIn.combine` and `DerivesIn.trans`.
- `DerivesIn.append_split` — a derivation from a concatenation splits into derivations of
  the two parts and the step counts add; with
  `ContextFreeGrammar.produces_append_cases`, that a rewriting step of a concatenation
  rewrites one of the two parts and cannot straddle them. This is the structural fact the
  stack discipline mirrors.
- `mem_ruleTerminals_of_derives` — every terminal of a derived string either was already
  there or comes from a rule's right-hand side. This is why finitely many reading
  transitions suffice even when the terminal type is infinite.

## Examples

[`Examples`](../../../Silmaril/Computability/Pushdown/Examples.lean) carries, over a
two-letter alphabet:

- `pairTransition`, a generalized ε-move that consumes two stack symbols in one step and
  pushes one — not a single step of a classical pop-one automaton — with its behaviour
  checked by computation, including that the whole of `pop` must match and that an ε-move
  does not advance the head.
- `nestedPda`, the automaton the bridge builds from
  [`Silmaril.Accept.Grammar.nested`](../../accept-grammar.md) at `a` and `b` — the grammar
  `S → a S b | ε`. `languageByEmptyStack_nestedPda_eq_language` is the bridge at that
  grammar, its three side conditions discharged by `decide`, and
  **`languageByEmptyStack_nestedPda`** composes it with that topic's proved
  `Accept.Grammar.lang_nested` to give

  ```
  nestedPda.languageByEmptyStack = Accept.Grammar.nestedLang Letter.a Letter.b
  ```

  a statement about the set of words `aⁿbⁿ` with no grammar left in it. Reusing the
  already-proved language of that grammar is what makes this a recognition result rather
  than a bridge instance at an uncharacterised grammar.
- `nestedWitness`, an explicit witness run on `a a b b`, with `replay` and
  `Machine.acceptsWith` checked, and the same witness checked to *fail* on `a b` — a fact
  about that witness, not a rejection of `a b`.
- `nested_mem_nestedLang` and `nil_mem_nestedLang`: memberships in `{aⁿbⁿ}` proved by
  running the automaton on a checked witness and transporting along the bridge. No
  derivation is ever written down. This is the point of having finite witnesses.
- The finite-control bound applied to this machine, through
  `Machine.state_mem_controlStates_of_initial` and
  `Machine.stack_subset_stackSymbols_of_initial`.

## Where this goes: alternation, conjunction and EXPTIME

This slice is the deterministic-stack, existential-nondeterminism layer. A later precise
bridge to `EXPTIME` (as defined in
[`Complexity.Defs`](../../../Silmaril/Computability/Complexity/Defs.lean), over the finite
TM2 programs and the `2^(n^O(1))` clocks of
[`UniformHaltingClock`](../../../Silmaril/Computability/UniformHaltingClock/Defs.lean)) needs
a model with *universal* branching as well. Naming the intended targets, with what the
literature says about them and an explicit note that **none of it is proved here**:

- **Alternating pushdown automata (APDA).** Now partly built, in
  [Alternating pushdown automata](pushdown-alternating.md): existential transitions and
  universal branching groups over this topic's transition data, with a proved conservative
  embedding of the automata here. That topic proves no complexity statement either, and
  its presentation is deliberately not the state-partitioned one described next. In the
  state-partitioned presentation the control states are split into existential and
  universal ones, and acceptance is an accepting *tree* of configurations rather than a
  path. The model is due to Chandra, Kozen and Stockmeyer (*Alternation*, JACM 28(1),
  1981, 114–133). Ladner, Lipton and Stockmeyer (*Alternating Pushdown and Stack
  Automata*, SIAM J. Comput. 13(1), February 1984, 135–155, doi:10.1137/0213010; earlier
  as *Alternating Pushdown Automata (Preliminary Report)*, FOCS 1978, 92–106) prove that
  the languages accepted by one-way APDA are exactly the EXPTIME languages.
- **The EXPTIME decision problem to target.** The uniform acceptance problem for
  alternating pushdown automata — given an APDA `M` and a word `w`, does `M` accept `w`?
  — is the appropriate complete problem on that side, the uniform reading of the same
  characterization. A bridge would relate it to `EXPTIME` in
  `Silmaril.Computability.Complexity` in one direction at a time: a simulation of an APDA
  by a clocked TM2 program, and a simulation of an exponential-time program by an APDA.
  Each direction is a separate obligation.
- **Conjunctive models on the grammar side.** Two different ones, and the difference
  matters for which complexity class they reach. *Alternating context-free grammars*
  (Moriya, *A grammatical characterization of alternating pushdown automata*, Theoretical
  Computer Science 67(1), 1989, 75–85, doi:10.1016/0304-3975(89)90023-6) characterize
  APDA, so they are the grammar-side route to the EXPTIME statement above. *Conjunctive
  grammars* (Okhotin, *Conjunctive grammars*, Journal of Automata, Languages and
  Combinatorics, 2001) are the synchronized variant: Aizikowitz and Kaminski
  (*Conjunctive Grammars and Alternating Pushdown Automata*, WoLLIC 2008, LNCS 5110,
  44–55, doi:10.1007/978-3-540-69937-8_6; journal version Acta Informatica 50(3), 2013,
  175–197) show they correspond to *synchronized* alternating pushdown automata, a
  strictly more restricted device. Conjunctive grammars are therefore the right model for
  a conjunctive-parsing slice, not for the EXPTIME statement.

Nothing in the library asserts any of these characterizations, and nothing here defines
an alternating or conjunctive model yet. The generalized transition shape (`pop` and
`push` arbitrary words) and the separation of the final condition from the machine are
what the alternating extension is meant to reuse: an APDA over the same `Transition` data
adds a classification of the control states and replaces the existential
`Machine.AcceptsWith` by an accepting-tree condition, leaving the step relation, the frame
lemmas and the witness machinery as they are.

## What is not proved

- **No equivalence of the acceptance conditions.** That acceptance by empty stack and
  acceptance by final state define the same class of languages — the standard construction
  adding a bottom marker and a draining state — is **not** proved. The grammar bridge is
  stated for empty-stack acceptance only, and no statement here transfers it to final-state
  acceptance.
- **No PDA-to-grammar direction.** `ofRules` gives every context-free language to a
  pushdown automaton. The converse — every language accepted by a pushdown automaton is
  context-free, by the triple construction `[q, A, p]` — is **not** proved, so
  "pushdown-recognizable = context-free" is not available, in either reading of
  acceptance.
- **No determinism, no closure properties, no pumping.** There is no deterministic
  pushdown automaton, no proof that the accepted languages are closed under union,
  concatenation or intersection with a regular language, and no pumping or Parikh
  statement.
- **No alternation, no complexity bridge.** As above: no alternating or conjunctive
  model, no connection to `Silmaril.Computability.Complexity`, and no claim about EXPTIME.
- **No rejection and no decision procedure.** The witness characterization bounds nothing,
  so no statement here lets a word be shown *not* to be accepted. There is no decidability
  result for any of the languages, and the `Examples` check that a particular witness
  fails on `a b` is a fact about that witness only.
- The checks in `Examples` are computations on fixed words and fixed witnesses. The
  statements quantified over all words are `languageByEmptyStack_nestedPda` and the
  general bridge theorems.
