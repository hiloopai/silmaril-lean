# Positive conjunctive grammars

A *positive conjunctive grammar* extends a context-free grammar with conjunction on the
right-hand side of a rule: a rule is `A → α₁ & … & αₙ`, and it derives a word when **every**
conjunct derives *that same* word. Conjunction is the only addition — there is no negation,
so the grammar is positive and its semantics is a least fixed point. The formalism is
Okhotin's (*Conjunctive grammars*, Journal of Automata, Languages and Combinatorics, 2001).

[`Conjunctive.Defs`](../../../Silmaril/Computability/Conjunctive/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Conjunctive/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Conjunctive/Examples.lean)

## Syntax

A `Rule` is a nonterminal together with a `List` of conjuncts, each a string over Mathlib's
`Symbol T N` — the same symbols `ContextFreeGrammar` uses, so the embedding below relates
this formalism to Mathlib's context-free languages and not to a private notion of them. A
`Grammar` carries its nonterminal type, an initial nonterminal and a `List` of rules, so a
grammar is finite data.

## Semantics: least and finite derivations

`DerivesWith rules β w` relates a *string* `β` to the *word* `w` it derives:

- `nil`: the empty string derives the empty word;
- `terminal`: a terminal at the head of the string is the same letter at the head of the
  word;
- `nonterminal`: a nonterminal at the head is rewritten by a rule for it — every conjunct
  of the rule derives the same prefix `w₁` of the word, and the rest of the string derives
  the rest `w₂`.

`Grammar.Derives` is this at the grammar's own rules (`Grammar.derives_iff_derivesWith`),
and `Grammar.language` is the set of words the initial nonterminal derives. Being an
inductive predicate, `DerivesWith` is the *least* such relation: a proof of it is a finite
derivation tree and nothing is derived by an infinite regress. The relation is stated for a
rule *list* rather than for a grammar because it depends only on the rules, and because an
index mentioning `g.NT` cannot be inverted; the `nonterminal` constructor names the
nonterminal in a separate `hinput` hypothesis for the same reason, so a derivation can be
taken apart (`eq_of_derivesWith_singleton_terminal`, and
`Examples.conflict_not_derives` which needs it).

### Conventions

**Words, not sentential forms.** `Derives` relates a string to a finished word, unlike
`ContextFreeGrammar.Derives`, which rewrites sentential forms step by step. A step-by-step
rewriting semantics does not work for conjunction, because the conjuncts of one rule must
be checked against the *same* word rather than against independent parts of one sentential
form. That is why the semantics is given directly as a derivation relation.
`language_ofContextFreeRules` proves the two presentations agree on the context-free case,
so nothing is lost by the change.

**The conjuncts share the word.** The obligation is
`∀ α ∈ r.conjuncts, DerivesWith rules α w₁` — one and the same `w₁` for every conjunct. The
conjuncts are not given separate pieces of the word. `Examples.conflict_not_derives` shows
this bites: a rule whose two conjuncts demand different single letters derives nothing at
all, so conjunction restricts rather than decorates.

**The empty conjunction.** A rule with `conjuncts = []` is the empty intersection: its
obligation is vacuous, so `w₁` is unconstrained and the rule's nonterminal derives **every**
word (`derivesWith_of_conjuncts_nil`, and `Examples.vacuousGrammar_derives`). This is the
grammar-side counterpart of the empty universal branching group in
[alternating pushdown automata](pushdown-alternating.md), and like it, it is deliberate and
is the only vacuous derivation here. Okhotin's grammars require at least one conjunct;
`Grammar.Proper` names that restriction, and **no theorem in the topic assumes it** — the
embedding and the fragment characterization below hold without it, because the grammars
they produce have exactly one conjunct per rule.

## The context-free embedding

`Rule.ofContextFree` makes a context-free rule a conjunctive rule with one conjunct, and
`ofContextFreeRules initial rules` is the resulting grammar — a computable definition over
plain lists. The theorem, in
[`Thms`](../../../Silmaril/Computability/Conjunctive/Thms.lean):

```
theorem language_ofContextFreeRules
    (hforward : ∀ r ∈ rules, r ∈ g.rules) (hbackward : ∀ r ∈ g.rules, r ∈ rules) :
    (ofContextFreeRules g.initial rules).language = g.language
```

Both inclusions are proved, with `language_ofContextFree` as the `Finset.toList` instance
for a Mathlib grammar and `exists_grammar_language_eq` for an arbitrary
`Language.IsContextFree`.

- **Forward** (`contextFree_of_derivesWith`): a conjunctive derivation whose rules all have
  one conjunct is read as a context-free rewriting. The single conjunct of the rule used at
  a nonterminal gives one `ContextFreeGrammar.Produces` step, by
  `Pushdown.ContextFreeGrammar.produces_singleton_iff`.
- **Backward** (`derives_of_derivesIn`): the recursion is on the number of context-free
  rewriting steps, with an inner recursion on the string — a nonterminal consumes a step, a
  terminal shortens the string. This reuses the counted derivations `DerivesIn` and
  `DerivesIn.append_split` from [the pushdown topic](pushdown.md), which is what they were
  stated for.

## The one-conjunct fragment is exactly the context-free languages

An explicit restricted fragment with its semantics preserved in **both** directions.
`Grammar.OneConjunct g` says every rule of `g` has exactly one conjunct, and

```
theorem isContextFree_iff_exists_oneConjunct :
    Language.IsContextFree L ↔ ∃ g : Grammar T, g.OneConjunct ∧ g.language = L
```

The left-to-right direction is the embedding (`oneConjunct_ofContextFreeRules`: the
construction lands in the fragment). The right-to-left direction reads a one-conjunct rule
back as a context-free rule (`Rule.toContextFree`, which concatenates the conjuncts and so
is the inverse on this fragment — `ofContextFree_toContextFree`) and applies the embedding
to the result. So the fragment is a context-free grammar written in redundant syntax, with
nothing gained and nothing lost.

This says **nothing** about grammars with more than one conjunct, in either direction.

## Examples

[`Examples`](../../../Silmaril/Computability/Conjunctive/Examples.lean):

- `agree`: `S → (a a) & X` with `X → a a`. Two conjuncts demanding the same word by
  different routes; `agree_derives` derives `a a` along it.
- `conflict`: `S → a & b`. `conflict_not_derives` proves **no** word is derived, since the
  conjuncts would have to derive one word while demanding different letters, and
  `conflict_not_mem_language` restates it for the language.
- `vacuousGrammar`: the one rule with no conjuncts. `vacuousGrammar_derives` derives every
  word and `vacuousGrammar_not_proper` records that it is exactly what `Proper` excludes.
- `nestedConj`: the embedding at `Silmaril.Accept.Grammar.nested`, composed with that
  topic's proved `lang_nested`, so `language_nestedConj` says the conjunctive grammar's
  language is exactly the words `aⁿbⁿ` — a statement about a set of words with no grammar
  left in it — and `isContextFree_nestedConj` carries it back through the fragment
  characterization.

## What this is not, and what is not proved

The literature's reason for caring about conjunctive grammars is a correspondence with a
*restricted* alternating automaton, and that correspondence is **not** formalized here.

- **No automaton correspondence.** Aizikowitz and Kaminski (*Conjunctive Grammars and
  Alternating Pushdown Automata*, WoLLIC 2008, LNCS 5110, 44–55,
  doi:10.1007/978-3-540-69937-8_6; journal version Acta Informatica 50(3), 2013, 175–197)
  show conjunctive grammars correspond to *synchronized* alternating pushdown automata.
  Nothing here defines a synchronized automaton or relates these grammars to the
  alternating automata of [that topic](pushdown-alternating.md). In particular **nothing
  equates conjunctive grammars with arbitrary alternating pushdown automata**: the
  arbitrary automaton is the stronger device, and the grammar form that matches it is
  *alternating* context-free grammars (Moriya, *A grammatical characterization of
  alternating pushdown automata*, Theoretical Computer Science 67(1), 1989, 75–85,
  doi:10.1016/0304-3975(89)90023-6), which are also not defined here.
- **No complexity statement.** The membership problem for conjunctive grammars, its
  complexity, and any relation to `Silmaril.Computability.Complexity` are untouched. No
  EXPTIME claim is made anywhere in this topic, in either the fixed-grammar or the uniform
  reading.
- **No negation and no Boolean grammars.** Only positive conjunction. Boolean grammars,
  linear conjunctive grammars and their automaton counterparts are not defined.
- **Beyond one conjunct, nothing is characterized.** No language outside the context-free
  ones is shown to be generated by a conjunctive grammar, no closure property is proved,
  and the classical examples (such as `aⁿbⁿcⁿ` as an intersection) are not formalized. The
  only language identified exactly is `aⁿbⁿ`, through the one-conjunct fragment.
- **No decision procedure and no parsing.** `Examples.conflict_not_derives` is a proof
  about one grammar, not a decision procedure; nothing here decides membership.
