module

public import Silmaril.Computability.Conjunctive.Defs
import Silmaril.Proofs.Computability.Conjunctive.Embedding

public section

namespace Silmaril.Computability.Conjunctive

universe u

variable {T : Type u} {N : Type}

open Silmaril.Computability.Pushdown (DerivesIn)

/-! ## The derivation relation

`Grammar.Derives` is `DerivesWith` at the grammar's own rules, so the relation depends only
on the rules. -/

theorem Grammar.derives_iff_derivesWith {g : Grammar T} {β : List (Symbol T g.NT)}
    {w : List T} : g.Derives β w ↔ DerivesWith g.rules β w := Iff.rfl

theorem Grammar.mem_language_iff {g : Grammar T} {w : List T} :
    w ∈ g.language ↔ g.Derives [Symbol.nonterminal g.initial] w := Iff.rfl

/-- A word of terminals derives itself. -/
theorem derivesWith_map_terminal (rules : List (Rule T N)) (w : List T) :
    DerivesWith rules (w.map Symbol.terminal) w :=
  Proofs.Computability.Conjunctive.derivesWith_map_terminal rules w

/-- Only the empty word is derived by the empty string. -/
theorem eq_nil_of_derivesWith_nil {rules : List (Rule T N)} {w : List T}
    (h : DerivesWith rules [] w) : w = [] :=
  Proofs.Computability.Conjunctive.eq_nil_of_derivesWith_nil h

/-- A single terminal derives only its own letter. -/
theorem eq_of_derivesWith_singleton_terminal {rules : List (Rule T N)} {a : T} {w : List T}
    (h : DerivesWith rules [Symbol.terminal a] w) : w = [a] :=
  Proofs.Computability.Conjunctive.eq_of_derivesWith_singleton_terminal h

/-- Derivations of adjacent strings concatenate. The conjunct derivations are untouched:
only the tail of the string grows. -/
theorem derivesWith_append {rules : List (Rule T N)} {β₁ β₂ : List (Symbol T N)}
    {w₁ w₂ : List T} (h₁ : DerivesWith rules β₁ w₁) (h₂ : DerivesWith rules β₂ w₂) :
    DerivesWith rules (β₁ ++ β₂) (w₁ ++ w₂) :=
  Proofs.Computability.Conjunctive.derivesWith_append h₁ h₂

/-- **The empty conjunction.** A rule with no conjuncts is the empty intersection: its
conjunct obligation is vacuous, so its nonterminal derives *every* word. This is the
grammar-side counterpart of the empty universal branching group in
`Silmaril.Computability.Pushdown.Alternating`, and the only vacuous derivation here.
`Grammar.Proper` is the restriction that rules out such rules; nothing else needs it. -/
theorem derivesWith_of_conjuncts_nil {rules : List (Rule T N)} {r : Rule T N}
    (hr : r ∈ rules) (hconj : r.conjuncts = []) (w : List T) :
    DerivesWith rules [Symbol.nonterminal r.input] w :=
  Proofs.Computability.Conjunctive.derivesWith_of_conjuncts_nil hr hconj w

/-- A proper grammar has no rule with an empty conjunction. -/
theorem Grammar.conjuncts_ne_nil_of_proper {g : Grammar T} (h : g.Proper)
    {r : Rule T g.NT} (hr : r ∈ g.rules) : r.conjuncts ≠ [] := h r hr

/-! ## Context-free grammars as conjunctive grammars -/

theorem rules_ofContextFreeRules (initial : N) (rules : List (ContextFreeRule T N)) :
    (ofContextFreeRules initial rules).rules = rules.map Rule.ofContextFree :=
  Proofs.Computability.Conjunctive.rules_ofContextFreeRules initial rules

theorem initial_ofContextFreeRules (initial : N) (rules : List (ContextFreeRule T N)) :
    (ofContextFreeRules initial rules).initial = initial :=
  Proofs.Computability.Conjunctive.initial_ofContextFreeRules initial rules

theorem mem_rules_ofContextFreeRules_iff {initial : N}
    {rules : List (ContextFreeRule T N)} {r : Rule T N} :
    r ∈ (ofContextFreeRules initial rules).rules ↔
      ∃ r₀ ∈ rules, r = Rule.ofContextFree r₀ :=
  Proofs.Computability.Conjunctive.mem_rules_ofContextFreeRules_iff

/-- A one-conjunct rule read back as a context-free rule and forward again is itself. -/
theorem ofContextFree_toContextFree {r : Rule T N} {α : List (Symbol T N)}
    (h : r.conjuncts = [α]) : Rule.ofContextFree r.toContextFree = r :=
  Proofs.Computability.Conjunctive.ofContextFree_toContextFree h

theorem oneConjunct_ofContextFreeRules (initial : N)
    (rules : List (ContextFreeRule T N)) :
    (ofContextFreeRules initial rules).OneConjunct :=
  Proofs.Computability.Conjunctive.oneConjunct_ofContextFreeRules initial rules

/-! ## The embedding preserves the language

Both inclusions are proved. The forward direction turns a conjunctive derivation whose
rules all have one conjunct into a context-free rewriting; the backward direction recurses
on the number of context-free steps, with an inner recursion on the string, which is what
`Silmaril.Computability.Pushdown.DerivesIn.append_split` is for. -/

theorem contextFree_of_derivesWith {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hforward : ∀ r ∈ rules, r ∈ g.rules)
    {β : List (Symbol T g.NT)} {w : List T}
    (h : DerivesWith (rules.map Rule.ofContextFree) β w) :
    g.Derives β (w.map Symbol.terminal) :=
  Proofs.Computability.Conjunctive.contextFree_of_derivesWith hforward h

theorem derives_of_derivesIn {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hbackward : ∀ r ∈ g.rules, r ∈ rules)
    {β : List (Symbol T g.NT)} {w : List T} {n : Nat}
    (h : DerivesIn g β (w.map Symbol.terminal) n) :
    (ofContextFreeRules g.initial rules).Derives β w :=
  Proofs.Computability.Conjunctive.derives_of_derivesIn hbackward n n le_rfl β w h

/-- **The context-free embedding.** The conjunctive grammar built from a list presenting a
context-free grammar's rules generates exactly the language that grammar generates. -/
theorem language_ofContextFreeRules {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hforward : ∀ r ∈ rules, r ∈ g.rules)
    (hbackward : ∀ r ∈ g.rules, r ∈ rules) :
    (ofContextFreeRules g.initial rules).language = g.language :=
  Proofs.Computability.Conjunctive.language_ofContextFreeRules hforward hbackward

/-- The canonical conjunctive reading of a Mathlib context-free grammar generates the same
language. -/
theorem language_ofContextFree (g : ContextFreeGrammar T) :
    (ofContextFree g).language = g.language :=
  Proofs.Computability.Conjunctive.language_ofContextFree g

theorem exists_grammar_language_eq {L : Language T} (h : Language.IsContextFree L) :
    ∃ g : Grammar T, g.language = L :=
  Proofs.Computability.Conjunctive.exists_grammar_language_eq h

/-! ## The one-conjunct fragment is exactly the context-free languages

An explicit restricted fragment with its semantics preserved in both directions: a grammar
whose every rule has a single conjunct is a context-free grammar in redundant syntax, and
every context-free language arises that way. Nothing here says anything about grammars with
more than one conjunct. -/

theorem isContextFree_language_of_oneConjunct {g : Grammar T} (h : g.OneConjunct) :
    Language.IsContextFree g.language :=
  Proofs.Computability.Conjunctive.isContextFree_language_of_oneConjunct h

/-- A language is context-free exactly when some conjunctive grammar with one conjunct per
rule generates it. -/
theorem isContextFree_iff_exists_oneConjunct {L : Language T} :
    Language.IsContextFree L ↔ ∃ g : Grammar T, g.OneConjunct ∧ g.language = L :=
  Proofs.Computability.Conjunctive.isContextFree_iff_exists_oneConjunct

end Silmaril.Computability.Conjunctive
