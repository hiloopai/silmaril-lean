module

public import Silmaril.Computability.Pushdown.Grammar.Defs
public import Silmaril.Computability.Pushdown.Thms
import Silmaril.Proofs.Computability.Pushdown.Grammar

public section

namespace Silmaril.Computability.Pushdown

universe u

variable {T : Type u} {N : Type}

/-! ## Counted derivations

`DerivesIn g u v n` presents `ContextFreeGrammar.Derives` with its step count. -/

theorem derivesIn_iff {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    g.Derives u v ↔ ∃ n, DerivesIn g u v n :=
  Proofs.Computability.Pushdown.derivesIn_iff

theorem derivesIn_zero_iff {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    DerivesIn g u v 0 ↔ v = u :=
  Proofs.Computability.Pushdown.derivesIn_zero_iff

theorem DerivesIn.derives {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    {n : Nat} (h : DerivesIn g u v n) : g.Derives u v := derivesIn_iff.2 ⟨n, h⟩

theorem DerivesIn.append_left {g : ContextFreeGrammar T} {v w : List (Symbol T g.NT)}
    {n : Nat} (h : DerivesIn g v w n) (p : List (Symbol T g.NT)) :
    DerivesIn g (p ++ v) (p ++ w) n :=
  Proofs.Computability.Pushdown.derivesIn_append_left h p

theorem DerivesIn.append_right {g : ContextFreeGrammar T} {v w : List (Symbol T g.NT)}
    {n : Nat} (h : DerivesIn g v w n) (p : List (Symbol T g.NT)) :
    DerivesIn g (v ++ p) (w ++ p) n :=
  Proofs.Computability.Pushdown.derivesIn_append_right h p

theorem DerivesIn.trans {g : ContextFreeGrammar T} {u v w : List (Symbol T g.NT)}
    {m n : Nat} (h : DerivesIn g u v m) (h' : DerivesIn g v w n) :
    DerivesIn g u w (m + n) :=
  Proofs.Computability.Pushdown.derivesIn_trans h h'

/-- Two derivations side by side derive the concatenation, in the sum of their steps. -/
theorem DerivesIn.combine {g : ContextFreeGrammar T}
    {β₁ β₂ u₁ u₂ : List (Symbol T g.NT)} {m n : Nat}
    (h₁ : DerivesIn g β₁ u₁ m) (h₂ : DerivesIn g β₂ u₂ n) :
    DerivesIn g (β₁ ++ β₂) (u₁ ++ u₂) (m + n) :=
  Proofs.Computability.Pushdown.derivesIn_combine h₁ h₂

/-- A derivation from a concatenation splits into derivations of the two parts, and the
step counts add. This is the structural fact the stack discipline of `ofRules` mirrors: the
automaton rewrites the top of the stack, and what lies below it is derived separately. -/
theorem DerivesIn.append_split {g : ContextFreeGrammar T} {n : Nat}
    {β₁ β₂ u : List (Symbol T g.NT)} (h : DerivesIn g (β₁ ++ β₂) u n) :
    ∃ u₁ u₂ n₁ n₂, u = u₁ ++ u₂ ∧ n₁ + n₂ = n ∧
      DerivesIn g β₁ u₁ n₁ ∧ DerivesIn g β₂ u₂ n₂ :=
  Proofs.Computability.Pushdown.derivesIn_append_split n β₁ β₂ u h

/-- A string with no nonterminal cannot be rewritten. -/
theorem eq_of_derivesIn_no_nonterminal {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} {n : Nat} (h : DerivesIn g u v n)
    (hu : ∀ A : g.NT, Symbol.nonterminal A ∉ u) : v = u :=
  Proofs.Computability.Pushdown.eq_of_derivesIn_no_nonterminal h hu

/-- A rewriting step of a concatenation rewrites one of its two parts: a context-free rule
rewrites a single nonterminal, so no step straddles the split. -/
theorem ContextFreeGrammar.produces_append_cases {g : ContextFreeGrammar T}
    {β₁ β₂ γ : List (Symbol T g.NT)} (h : g.Produces (β₁ ++ β₂) γ) :
    (∃ β₁', γ = β₁' ++ β₂ ∧ g.Produces β₁ β₁') ∨
      (∃ β₂', γ = β₁ ++ β₂' ∧ g.Produces β₂ β₂') :=
  Proofs.Computability.Pushdown.produces_append_cases h

/-- A rewriting step from a single nonterminal applies a rule for it at the root. -/
theorem ContextFreeGrammar.produces_singleton_iff {g : ContextFreeGrammar T} {A : g.NT}
    {v : List (Symbol T g.NT)} :
    g.Produces [Symbol.nonterminal A] v ↔ ∃ r ∈ g.rules, r.input = A ∧ v = r.output :=
  Proofs.Computability.Pushdown.produces_singleton_iff

/-! ## The terminals a grammar can produce -/

theorem mem_ruleTerminals {rules : List (ContextFreeRule T N)}
    {r : ContextFreeRule T N} {a : T} (hr : r ∈ rules)
    (ha : Symbol.terminal a ∈ r.output) : a ∈ ruleTerminals rules :=
  Proofs.Computability.Pushdown.mem_ruleTerminals hr ha

/-- Every terminal of a derived string either was already there or comes from the
right-hand side of a rule. -/
theorem mem_ruleTerminals_of_derives {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r ∈ g.rules, r ∈ rules)
    {β u : List (Symbol T g.NT)} (h : g.Derives β u) {a : T}
    (ha : Symbol.terminal a ∈ u) :
    Symbol.terminal a ∈ β ∨ a ∈ ruleTerminals rules :=
  Proofs.Computability.Pushdown.mem_ruleTerminals_of_derives hrules h ha

/-- The words a grammar derives use only the terminals of its rules, so the automaton's
reading transitions are finitely many even when the terminal type is infinite. -/
theorem mem_ruleTerminals_of_mem_language {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r ∈ g.rules, r ∈ rules)
    {w : List T} (hw : w ∈ g.language) {a : T} (ha : a ∈ w) :
    a ∈ ruleTerminals rules :=
  Proofs.Computability.Pushdown.mem_ruleTerminals_of_mem_language hrules hw ha

/-! ## The transitions of the construction -/

theorem mem_transitions_ofRules_iff {initial : N}
    {rules : List (ContextFreeRule T N)} {alphabet : List T}
    {t : Transition Unit T (Symbol T N)} :
    t ∈ (ofRules initial rules alphabet).transitions ↔
      (∃ r ∈ rules, t = ruleTransition r) ∨ (∃ a ∈ alphabet, t = matchTransition a) :=
  Proofs.Computability.Pushdown.mem_transitions_ofRules_iff

/-- Applying a rule's ε-move: the nonterminal on top of the stack is replaced by the
rule's right-hand side, and the head does not move. -/
theorem applies_ruleTransition {r : ContextFreeRule T N} {w : List T}
    {β : List (Symbol T N)} :
    (ruleTransition r).Applies (grammarConfig w (Symbol.nonterminal r.input :: β))
      (grammarConfig w (r.output ++ β)) :=
  Proofs.Computability.Pushdown.applies_ruleTransition

/-- Matching a terminal: the head reads it and it is popped. -/
theorem applies_matchTransition {a : T} {w : List T} {β : List (Symbol T N)} :
    (matchTransition a).Applies (grammarConfig (a :: w) (Symbol.terminal a :: β))
      (grammarConfig w β) :=
  Proofs.Computability.Pushdown.applies_matchTransition

/-! ## The language of the construction

The two inclusions and the equality. The forward inclusion reads an accepting run as a
derivation of the word it read; the backward inclusion turns a derivation into a run,
rewriting the stack top by a rule and matching terminals against the head. -/

/-- An accepting run of `ofRules` is a derivation: a run that reads all its input and
empties the stack derives the word it read from the sentential form it started on. -/
theorem derives_of_reaches {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} {alphabet : List T}
    (hrules : ∀ r ∈ rules, r ∈ g.rules)
    {c c' : Config Unit T (Symbol T g.NT)}
    (h : (ofRules g.initial rules alphabet).Reaches c c')
    (hinput : c'.input = []) (hstack : c'.stack = []) :
    g.Derives c.stack (c.input.map Symbol.terminal) :=
  Proofs.Computability.Pushdown.derives_of_reaches hrules h hinput hstack

/-- A derivation is an accepting run: a derivation of `w` from the sentential form `β` is a
run that reads `w` with `β` on the stack and empties it. -/
theorem reaches_nil_of_derivesIn {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} {alphabet : List T}
    (hrules : ∀ r ∈ g.rules, r ∈ rules) {β : List (Symbol T g.NT)} {w : List T} {n : Nat}
    (hderiv : DerivesIn g β (w.map Symbol.terminal) n)
    (hw : ∀ a ∈ w, a ∈ alphabet) :
    (ofRules g.initial rules alphabet).Reaches (grammarConfig w β) (grammarConfig [] []) :=
  Proofs.Computability.Pushdown.reaches_nil_of_derivesIn hrules n n le_rfl β w hderiv hw

/-- **The grammar bridge.** The pushdown automaton built from a list presenting a
grammar's rules accepts, by empty stack, exactly the language the grammar generates.
`alphabet` may be any list containing the terminals of those rules. -/
theorem languageByEmptyStack_ofRules {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} {alphabet : List T}
    (hforward : ∀ r ∈ rules, r ∈ g.rules) (hbackward : ∀ r ∈ g.rules, r ∈ rules)
    (halphabet : ∀ a ∈ ruleTerminals rules, a ∈ alphabet) :
    (ofRules g.initial rules alphabet).languageByEmptyStack = g.language :=
  Proofs.Computability.Pushdown.languageByEmptyStack_ofRules hforward hbackward halphabet

/-- The canonical pushdown automaton of a Mathlib context-free grammar accepts, by empty
stack, exactly the grammar's language. -/
theorem languageByEmptyStack_ofGrammar (g : ContextFreeGrammar T) :
    (ofGrammar g).languageByEmptyStack = g.language :=
  Proofs.Computability.Pushdown.languageByEmptyStack_ofGrammar g

/-- Every context-free language is accepted by a generalized pushdown automaton, by empty
stack, with one control state. -/
theorem exists_ofRules_languageByEmptyStack_eq {L : Language T}
    (h : Language.IsContextFree L) :
    ∃ (N : Type) (initial : N) (rules : List (ContextFreeRule T N)) (alphabet : List T),
      (ofRules initial rules alphabet).languageByEmptyStack = L := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g.NT, g.initial, g.rules.toList, grammarTerminals g,
    languageByEmptyStack_ofRules (fun _ hr => Finset.mem_toList.1 hr)
      (fun _ hr => Finset.mem_toList.2 hr) fun _ ha => ha⟩

end Silmaril.Computability.Pushdown
