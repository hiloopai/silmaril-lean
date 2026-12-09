module

public import Silmaril.Computability.Conjunctive.Defs

public section

namespace Silmaril.Proofs.Computability.Conjunctive

open Silmaril.Computability.Conjunctive
open Silmaril.Computability.Pushdown

universe u

variable {T : Type u}

/-! ## Basic derivations -/

/-- A word of terminals derives itself. -/
theorem derivesWith_map_terminal {N : Type} (rules : List (Rule T N)) (w : List T) :
    DerivesWith rules (w.map Symbol.terminal) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .terminal ih

/-- Only the empty word is derived by the empty string. -/
theorem eq_nil_of_derivesWith_nil {N : Type} {rules : List (Rule T N)} {w : List T}
    (h : DerivesWith rules [] w) : w = [] := by
  cases h
  rfl

/-- A single terminal derives only its own letter. -/
theorem eq_of_derivesWith_singleton_terminal {N : Type} {rules : List (Rule T N)} {a : T}
    {w : List T} (h : DerivesWith rules [Symbol.terminal a] w) : w = [a] := by
  cases h with
  | terminal h' => simp [eq_nil_of_derivesWith_nil h']

/-- Derivations of adjacent strings concatenate. The conjunct derivations are untouched:
only the tail of the string grows. -/
theorem derivesWith_append {N : Type} {rules : List (Rule T N)}
    {β₁ β₂ : List (Symbol T N)} {w₁ w₂ : List T}
    (h₁ : DerivesWith rules β₁ w₁) (h₂ : DerivesWith rules β₂ w₂) :
    DerivesWith rules (β₁ ++ β₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | terminal _ ih => exact .terminal ih
  | @nonterminal A r hr hinput u₁ u₂ β hconj _ _ ihβ =>
    rw [List.cons_append, show u₁ ++ u₂ ++ w₂ = u₁ ++ (u₂ ++ w₂) from by simp]
    exact .nonterminal hr hinput hconj ihβ

/-- A rule with no conjuncts is the empty intersection: its nonterminal derives every
word, because the conjunct obligation is vacuous. -/
theorem derivesWith_of_conjuncts_nil {N : Type} {rules : List (Rule T N)} {r : Rule T N}
    (hr : r ∈ rules) (hconj : r.conjuncts = []) (w : List T) :
    DerivesWith rules [Symbol.nonterminal r.input] w := by
  have h : DerivesWith rules (Symbol.nonterminal r.input :: []) (w ++ []) :=
    .nonterminal hr rfl (by simp [hconj]) .nil
  simpa using h

/-! ## The one-conjunct reading -/

theorem ofContextFree_toContextFree {N : Type} {r : Rule T N} {α : List (Symbol T N)}
    (h : r.conjuncts = [α]) : Rule.ofContextFree r.toContextFree = r := by
  cases r with
  | mk input conjuncts =>
    subst h
    simp [Rule.ofContextFree, Rule.toContextFree]

theorem rules_ofContextFreeRules {N : Type} (initial : N)
    (rules : List (ContextFreeRule T N)) :
    (ofContextFreeRules initial rules).rules = rules.map Rule.ofContextFree := rfl

theorem initial_ofContextFreeRules {N : Type} (initial : N)
    (rules : List (ContextFreeRule T N)) :
    (ofContextFreeRules initial rules).initial = initial := rfl

theorem oneConjunct_ofContextFreeRules {N : Type} (initial : N)
    (rules : List (ContextFreeRule T N)) :
    (ofContextFreeRules initial rules).OneConjunct := by
  intro r hr
  obtain ⟨r₀, _, rfl⟩ := List.mem_map.1 hr
  exact ⟨r₀.output, rfl⟩

theorem mem_rules_ofContextFreeRules_iff {N : Type} {initial : N}
    {rules : List (ContextFreeRule T N)} {r : Rule T N} :
    r ∈ (ofContextFreeRules initial rules).rules ↔
      ∃ r₀ ∈ rules, r = Rule.ofContextFree r₀ :=
  ⟨fun h => (List.mem_map.1 h).imp fun _ hh => ⟨hh.1, hh.2.symm⟩,
    fun h => List.mem_map.2 (h.imp fun _ hh => ⟨hh.1, hh.2.symm⟩)⟩

/-! ## Conjunctive derivations of a one-conjunct grammar are context-free derivations -/

theorem contextFree_of_derivesWith {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hforward : ∀ r ∈ rules, r ∈ g.rules)
    {β : List (Symbol T g.NT)} {w : List T}
    (h : DerivesWith (rules.map Rule.ofContextFree) β w) :
    g.Derives β (w.map Symbol.terminal) := by
  induction h with
  | nil => simpa using Relation.ReflTransGen.refl
  | @terminal a β w _ ih =>
    rw [List.map_cons]
    simpa using ih.append_left [Symbol.terminal a]
  | @nonterminal A r hr hinput w₁ w₂ β _ _ ihconj ihβ =>
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    subst hinput
    have hconj : g.Derives r₀.output (w₁.map Symbol.terminal) :=
      ihconj r₀.output (by simp [Rule.ofContextFree])
    have hstep : g.Produces [Symbol.nonterminal r₀.input] r₀.output :=
      ContextFreeGrammar.produces_singleton_iff.2 ⟨r₀, hforward r₀ hr₀, rfl, rfl⟩
    have hhead : g.Derives [Symbol.nonterminal r₀.input] (w₁.map Symbol.terminal) :=
      hstep.trans_derives hconj
    have : g.Derives ([Symbol.nonterminal r₀.input] ++ β)
        (w₁.map Symbol.terminal ++ w₂.map Symbol.terminal) :=
      (hhead.append_right β).trans (ihβ.append_left (w₁.map Symbol.terminal))
    simpa [Rule.ofContextFree] using this

/-! ## Context-free derivations are conjunctive derivations

The recursion is on the number of context-free rewriting steps, with an inner recursion on
the string: a nonterminal consumes a step, a terminal shortens the string. This is the
shape `DerivesIn.append_split` from `Silmaril.Computability.Pushdown` is for. -/

theorem derives_of_derivesIn {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hbackward : ∀ r ∈ g.rules, r ∈ rules) :
    ∀ (n k : Nat), k ≤ n → ∀ (β : List (Symbol T g.NT)) (w : List T),
      DerivesIn g β (w.map Symbol.terminal) k →
      (ofContextFreeRules g.initial rules).Derives β w := by
  intro n
  induction n with
  | zero =>
    intro k hk β w hderiv
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    cases hderiv
    exact derivesWith_map_terminal _ w
  | succ n ih =>
    have inner : ∀ (β : List (Symbol T g.NT)) (k : Nat) (w : List T), k ≤ n + 1 →
        DerivesIn g β (w.map Symbol.terminal) k →
        (ofContextFreeRules g.initial rules).Derives β w := by
      intro β
      induction β with
      | nil =>
        intro k w _ hderiv
        obtain rfl : w = [] := by
          simpa using
            Silmaril.Computability.Pushdown.eq_of_derivesIn_no_nonterminal hderiv
              (fun _ => by simp)
        exact .nil
      | cons x β ihβ =>
        intro k w hk hderiv
        obtain ⟨u₁, u₂, k₁, k₂, hu, hcount, h₁, h₂⟩ :=
          Silmaril.Computability.Pushdown.DerivesIn.append_split
            (β₁ := [x]) (β₂ := β) (by simpa using hderiv)
        obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.1 hu
        subst hw₂
        cases x with
        | terminal a =>
          have hu₁ : u₁ = [Symbol.terminal a] :=
            Silmaril.Computability.Pushdown.eq_of_derivesIn_no_nonterminal h₁
              (fun _ => by simp)
          rw [hu₁] at hw₁
          obtain rfl : w₁ = [a] := by
            rcases w₁ with _ | ⟨b, w₁⟩
            · simp at hw₁
            · rcases w₁ with _ | ⟨c, w₁⟩
              · simpa using hw₁
              · simp at hw₁
          exact .terminal (ihβ k₂ w₂ (by omega) h₂)
        | nonterminal A =>
          cases k₁ with
          | zero =>
            rw [Silmaril.Computability.Pushdown.derivesIn_zero_iff.1 h₁] at hw₁
            simp at hw₁
          | succ k₁' =>
            cases h₁ with
            | head hprod hrest =>
              obtain ⟨r, hr, rfl, rfl⟩ :=
                ContextFreeGrammar.produces_singleton_iff.1 hprod
              have hrest' : DerivesIn g r.output (w₁.map Symbol.terminal) k₁' := by
                rw [hw₁]; exact hrest
              refine DerivesWith.nonterminal
                (r := Rule.ofContextFree r)
                (List.mem_map.2 ⟨r, hbackward r hr, rfl⟩) rfl
                (w₁ := w₁) (w₂ := w₂) ?_ (ihβ k₂ w₂ (by omega) h₂)
              intro α hα
              obtain rfl : α = r.output := by
                simpa [Rule.ofContextFree] using hα
              exact ih k₁' (by omega) r.output w₁ hrest'
    intro k hk β w hderiv
    exact inner β k w hk hderiv

/-! ## The language of the embedding -/

/-- The conjunctive grammar built from a list presenting a context-free grammar's rules
generates exactly the language that grammar generates. Both inclusions are proved. -/
theorem language_ofContextFreeRules {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hforward : ∀ r ∈ rules, r ∈ g.rules)
    (hbackward : ∀ r ∈ g.rules, r ∈ rules) :
    (ofContextFreeRules g.initial rules).language = g.language := by
  ext w
  constructor
  · intro h
    exact contextFree_of_derivesWith (rules := rules) hforward h
  · intro h
    obtain ⟨n, hn⟩ := Silmaril.Computability.Pushdown.derivesIn_iff.1 h
    exact derives_of_derivesIn hbackward n n le_rfl _ w hn

theorem language_ofContextFree (g : ContextFreeGrammar T) :
    (ofContextFree g).language = g.language :=
  language_ofContextFreeRules (fun _ hr => Finset.mem_toList.1 hr)
    fun _ hr => Finset.mem_toList.2 hr

/-! ## The one-conjunct fragment generates exactly the context-free languages -/

theorem isContextFree_language_of_oneConjunct {g : Grammar T} (h : g.OneConjunct) :
    Language.IsContextFree g.language := by
  classical
  have hmap : (g.rules.map Rule.toContextFree).map Rule.ofContextFree = g.rules := by
    rw [List.map_map]
    calc g.rules.map (Rule.ofContextFree ∘ Rule.toContextFree)
        = g.rules.map id :=
          List.map_congr_left fun r hr => by
            obtain ⟨α, hα⟩ := h r hr
            simpa using ofContextFree_toContextFree hα
      _ = g.rules := by simp
  have hgrammar : ofContextFreeRules g.initial (g.rules.map Rule.toContextFree) = g := by
    rw [ofContextFreeRules, hmap]
  refine ⟨⟨g.NT, g.initial, (g.rules.map Rule.toContextFree).toFinset⟩, ?_⟩
  have key : (ofContextFreeRules g.initial (g.rules.map Rule.toContextFree)).language
      = (⟨g.NT, g.initial, (g.rules.map Rule.toContextFree).toFinset⟩ :
          ContextFreeGrammar T).language :=
    language_ofContextFreeRules
      (g := ⟨g.NT, g.initial, (g.rules.map Rule.toContextFree).toFinset⟩)
      (rules := g.rules.map Rule.toContextFree)
      (fun _ hr => List.mem_toFinset.2 hr) fun _ hr => List.mem_toFinset.1 hr
  rw [hgrammar] at key
  exact key.symm

/-- **The one-conjunct fragment.** A language is context-free exactly when some
conjunctive grammar with one conjunct per rule generates it. -/
theorem isContextFree_iff_exists_oneConjunct {L : Language T} :
    Language.IsContextFree L ↔ ∃ g : Grammar T, g.OneConjunct ∧ g.language = L := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨ofContextFree g, oneConjunct_ofContextFreeRules _ _, language_ofContextFree g⟩
  · rintro ⟨g, hone, rfl⟩
    exact isContextFree_language_of_oneConjunct hone

theorem exists_grammar_language_eq {L : Language T} (h : Language.IsContextFree L) :
    ∃ g : Grammar T, g.language = L := by
  obtain ⟨g, hone, hL⟩ := isContextFree_iff_exists_oneConjunct.1 h
  exact ⟨g, hL⟩

end Silmaril.Proofs.Computability.Conjunctive
