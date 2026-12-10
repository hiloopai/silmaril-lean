module

public import Silmaril.Computability.Pushdown.Grammar.Thms

/-!
# Positive conjunctive grammars

A *positive conjunctive grammar* extends a context-free grammar with conjunction on the
right-hand side of a rule: a rule is `A → α₁ & … & αₙ`, and it derives a word when **every**
conjunct derives *that same* word. Conjunction is the only addition — there is no negation,
so the grammar is positive and its semantics is a least fixed point. The formalism is
Okhotin's (*Conjunctive grammars*, Journal of Automata, Languages and Combinatorics, 2001).

## Syntax

A `Rule` is a nonterminal together with a `List` of conjuncts, each a string over
`Symbol T N` — Mathlib's symbols, the same ones `ContextFreeGrammar` uses. A `Grammar`
carries its nonterminal type, an initial nonterminal and a `List` of rules, so a grammar is
finite data that can be computed with.

## Semantics: least and finite derivations

`Grammar.Derives` is an inductive predicate relating a *string* to the *word* it derives:

* `nil`: the empty string derives the empty word;
* `terminal`: a terminal at the head is matched by the same letter at the head of the word;
* `nonterminal`: a nonterminal at the head is replaced using a rule for it — every conjunct
  of the rule must derive the same prefix `w₁` of the word, and the rest of the string
  derives the rest `w₂`.

Being inductive it is the *least* such relation, so a proof of `g.Derives β w` is a finite
derivation tree and nothing is derived by an infinite regress. The conjunct obligation is
`∀ α ∈ r.conjuncts, Derives g α w₁`, which is how the conjunction is read: all conjuncts
derive one and the same word. Conjuncts are not given separate pieces of the word.

## Conventions

* **Words, not sentential forms.** `Derives` relates a string to a finished word of
  terminals, unlike `ContextFreeGrammar.Derives`, which rewrites sentential forms step by
  step. A step-by-step rewriting semantics does not work for conjunction, because the
  conjuncts of one rule have to be checked against the *same* word rather than against
  independent parts of a sentential form. This is why the semantics is given directly as
  a derivation relation; `Thms.language_ofContextFreeRules` proves the two agree on the
  context-free case, so nothing is lost by the change of presentation.
* **The empty conjunction.** A rule with `conjuncts = []` is the empty intersection: its
  obligation is vacuous, so the prefix `w₁` is unconstrained and the rule's nonterminal
  derives **every** word (`Thms.derives_of_conjuncts_nil`). This is the grammar-side
  counterpart of the empty universal branching group in
  `Silmaril.Computability.Pushdown.Alternating`, and like it, it is deliberate and is the
  only vacuous derivation here. Okhotin's grammars require at least one conjunct;
  `Grammar.Proper` names that restriction, and no theorem below needs it.
* **No negation, no synchronization.** Only positive conjunction is defined. Boolean
  grammars, linear conjunctive grammars and the synchronized automata of the literature
  are not defined, and nothing here relates conjunctive grammars to the alternating
  pushdown automata of `Silmaril.Computability.Pushdown.Alternating`; see
  [docs/projects/computability/conjunctive-grammar.md](../../../docs/projects/computability/conjunctive-grammar.md).
-/

@[expose] public section

namespace Silmaril.Computability.Conjunctive

universe u

variable {T : Type u}

/-! ## Syntax -/

/-- A positive conjunctive rule `input → α₁ & … & αₙ`: the conjuncts are the strings
`α₁, …, αₙ`, every one of which must derive the word the rule derives. -/
structure Rule (T : Type u) (N : Type) where
  /-- The nonterminal the rule rewrites. -/
  input : N
  /-- The conjuncts, each a string of terminals and nonterminals. -/
  conjuncts : List (List (Symbol T N))
  deriving DecidableEq, Repr

/-- A positive conjunctive grammar over the terminals `T`. -/
structure Grammar (T : Type u) where
  /-- The type of nonterminals. -/
  NT : Type
  /-- The initial nonterminal. -/
  initial : NT
  /-- The rules, as finite data. -/
  rules : List (Rule T NT)

/-- `DerivesWith rules β w`: the string `β` derives the word `w` under `rules`, in a finite
derivation. The relation depends only on the rules, which is why it is stated for a rule
list rather than for a grammar; `Grammar.Derives` is this at the grammar's own rules. -/
inductive DerivesWith {N : Type} (rules : List (Rule T N)) :
    List (Symbol T N) → List T → Prop
  /-- The empty string derives the empty word. -/
  | nil : DerivesWith rules [] []
  /-- A terminal at the head of the string is the same letter at the head of the word. -/
  | terminal {a : T} {β : List (Symbol T N)} {w : List T} (h : DerivesWith rules β w) :
      DerivesWith rules (Symbol.terminal a :: β) (a :: w)
  /-- A nonterminal at the head is rewritten by a rule for it — `hinput` names the
  nonterminal so that a derivation can be inverted: **every** conjunct derives the same
  prefix `w₁`, and the rest of the string derives the rest of the word. With
  `r.conjuncts = []` the first obligation is empty and `w₁` is unconstrained. -/
  | nonterminal {A : N} {r : Rule T N} (hr : r ∈ rules) (hinput : r.input = A)
      {w₁ w₂ : List T} {β : List (Symbol T N)}
      (hconj : ∀ α ∈ r.conjuncts, DerivesWith rules α w₁)
      (hβ : DerivesWith rules β w₂) :
      DerivesWith rules (Symbol.nonterminal A :: β) (w₁ ++ w₂)

namespace Grammar

/-- `g.Derives β w`: the string `β` derives the word `w`, in a finite derivation. -/
def Derives (g : Grammar T) : List (Symbol T g.NT) → List T → Prop :=
  DerivesWith g.rules

/-- The language the grammar generates: the words its initial nonterminal derives. -/
def language (g : Grammar T) : Language T :=
  {w | g.Derives [Symbol.nonterminal g.initial] w}

/-- Okhotin's restriction: every rule has at least one conjunct, so no rule is the empty
intersection. No theorem in this topic assumes it. -/
def Proper (g : Grammar T) : Prop := ∀ r ∈ g.rules, r.conjuncts ≠ []

/-- The one-conjunct fragment: every rule has exactly one conjunct, so the grammar is a
context-free grammar written with redundant syntax.
`Thms.isContextFree_iff_exists_oneConjunct` proves this fragment generates exactly the
context-free languages. -/
def OneConjunct (g : Grammar T) : Prop := ∀ r ∈ g.rules, ∃ α, r.conjuncts = [α]

end Grammar

/-! ## Context-free grammars as conjunctive grammars -/

/-- A context-free rule as a conjunctive rule: one conjunct, its right-hand side. -/
def Rule.ofContextFree {N : Type} (r : ContextFreeRule T N) : Rule T N :=
  { input := r.input, conjuncts := [r.output] }

/-- A conjunctive rule read back as a context-free rule, by concatenating its conjuncts.
On a rule with one conjunct this inverts `Rule.ofContextFree`
(`Thms.ofContextFree_toContextFree`); on other rules it is just a total function with no
claim attached. -/
def Rule.toContextFree {N : Type} (r : Rule T N) : ContextFreeRule T N :=
  { input := r.input, output := r.conjuncts.flatten }

/-- The conjunctive grammar of a list of context-free rules: each rule becomes a rule with
one conjunct. `Thms.language_ofContextFreeRules` proves the language is unchanged. -/
def ofContextFreeRules {N : Type} (initial : N) (rules : List (ContextFreeRule T N)) :
    Grammar T :=
  { NT := N
    initial := initial
    rules := rules.map Rule.ofContextFree }

/-- The canonical conjunctive reading of a Mathlib context-free grammar. It is
noncomputable only because `Finset.toList` is; `ofContextFreeRules` is the computable
construction. -/
noncomputable def ofContextFree (g : ContextFreeGrammar T) : Grammar T :=
  ofContextFreeRules g.initial g.rules.toList

end Silmaril.Computability.Conjunctive
