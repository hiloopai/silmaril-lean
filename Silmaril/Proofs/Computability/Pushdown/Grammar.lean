module

public import Silmaril.Computability.Pushdown.Grammar.Defs
public import Silmaril.Proofs.Computability.Pushdown.Run

public section

namespace Silmaril.Proofs.Computability.Pushdown

open Silmaril.Computability.Pushdown

universe u

variable {T : Type u}

/-! ## Counted derivations

`DerivesIn` is `ContextFreeGrammar.Derives` with the step count recorded. The count is the
measure the backward inclusion of the grammar bridge recurses on. -/

theorem derivesIn_iff {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    g.Derives u v ↔ ∃ n, DerivesIn g u v n := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head hstep _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .head hstep hn⟩
  · rintro ⟨n, h⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih => exact Relation.ReflTransGen.head hstep ih

theorem derivesIn_append_left {g : ContextFreeGrammar T} {v w : List (Symbol T g.NT)}
    {n : Nat} (h : DerivesIn g v w n) (p : List (Symbol T g.NT)) :
    DerivesIn g (p ++ v) (p ++ w) n := by
  induction h with
  | refl => exact .refl _
  | head hstep _ ih => exact .head (hstep.append_left p) ih

theorem derivesIn_append_right {g : ContextFreeGrammar T} {v w : List (Symbol T g.NT)}
    {n : Nat} (h : DerivesIn g v w n) (p : List (Symbol T g.NT)) :
    DerivesIn g (v ++ p) (w ++ p) n := by
  induction h with
  | refl => exact .refl _
  | head hstep _ ih => exact .head (hstep.append_right p) ih

theorem derivesIn_trans {g : ContextFreeGrammar T} {u v w : List (Symbol T g.NT)}
    {m n : Nat} (h : DerivesIn g u v m) (h' : DerivesIn g v w n) :
    DerivesIn g u w (m + n) := by
  induction h with
  | refl => simpa using h'
  | @head a b c k hstep _ ih =>
    rw [show k + 1 + n = k + n + 1 from by omega]
    exact .head hstep (ih h')

/-- Two derivations side by side derive the concatenation, in the sum of their steps. -/
theorem derivesIn_combine {g : ContextFreeGrammar T}
    {β₁ β₂ u₁ u₂ : List (Symbol T g.NT)} {m n : Nat}
    (h₁ : DerivesIn g β₁ u₁ m) (h₂ : DerivesIn g β₂ u₂ n) :
    DerivesIn g (β₁ ++ β₂) (u₁ ++ u₂) (m + n) :=
  derivesIn_trans (derivesIn_append_right h₁ β₂) (derivesIn_append_left h₂ u₁)

theorem derivesIn_zero_iff {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    DerivesIn g u v 0 ↔ v = u := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .refl _

/-- A string with no nonterminal cannot be rewritten. -/
theorem eq_of_derivesIn_no_nonterminal {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} {n : Nat} (h : DerivesIn g u v n)
    (hu : ∀ A : g.NT, Symbol.nonterminal A ∉ u) : v = u := by
  cases h with
  | refl => rfl
  | head hstep _ =>
    obtain ⟨r, _, hmem⟩ := hstep.exists_nonterminal_input_mem
    exact absurd hmem (hu r.input)

theorem eq_of_derivesIn_terminals {g : ContextFreeGrammar T} {w : List T}
    {v : List (Symbol T g.NT)} {n : Nat}
    (h : DerivesIn g (w.map Symbol.terminal) v n) : v = w.map Symbol.terminal :=
  eq_of_derivesIn_no_nonterminal h fun _ => by simp

/-- A rewriting step of a concatenation rewrites one of its two parts; it cannot straddle
them, because a rule rewrites a single nonterminal. -/
theorem produces_append_cases {g : ContextFreeGrammar T}
    {β₁ β₂ γ : List (Symbol T g.NT)} (h : g.Produces (β₁ ++ β₂) γ) :
    (∃ β₁', γ = β₁' ++ β₂ ∧ g.Produces β₁ β₁') ∨
      (∃ β₂', γ = β₁ ++ β₂' ∧ g.Produces β₂ β₂') := by
  obtain ⟨r, hr, hrew⟩ := h
  obtain ⟨p, q, hsplit, rfl⟩ := hrew.exists_parts
  rw [List.append_assoc] at hsplit
  rcases List.append_eq_append_iff.1 hsplit with ⟨as, rfl, hβ₂⟩ | ⟨bs, rfl, hq⟩
  · refine Or.inr ⟨as ++ r.output ++ q, by simp, ⟨r, hr, ?_⟩⟩
    rw [hβ₂, ← List.append_assoc]
    exact ContextFreeRule.rewrites_of_exists_parts r as q
  · rcases bs with _ | ⟨x, bs⟩
    · refine Or.inr ⟨r.output ++ q, by simp, ⟨r, hr, ?_⟩⟩
      rw [show β₂ = [Symbol.nonterminal r.input] ++ q from by simpa using hq.symm]
      simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
    · simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      refine Or.inl ⟨p ++ r.output ++ bs, by simp, ⟨r, hr, ?_⟩⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r p bs

/-- A derivation from a concatenation splits into derivations of the two parts, and the
step counts add. This is the structural fact the pushdown automaton's stack discipline
mirrors. -/
theorem derivesIn_append_split {g : ContextFreeGrammar T} :
    ∀ (n : Nat) (β₁ β₂ u : List (Symbol T g.NT)), DerivesIn g (β₁ ++ β₂) u n →
      ∃ u₁ u₂ n₁ n₂, u = u₁ ++ u₂ ∧ n₁ + n₂ = n ∧
        DerivesIn g β₁ u₁ n₁ ∧ DerivesIn g β₂ u₂ n₂ := by
  intro n
  induction n with
  | zero =>
    intro β₁ β₂ u h
    cases h
    exact ⟨β₁, β₂, 0, 0, rfl, rfl, .refl _, .refl _⟩
  | succ n ih =>
    intro β₁ β₂ u h
    cases h with
    | head hprod hrest =>
      rcases produces_append_cases hprod with ⟨β₁', rfl, hstep⟩ | ⟨β₂', rfl, hstep⟩
      · obtain ⟨u₁, u₂, n₁, n₂, rfl, hcount, h₁, h₂⟩ := ih β₁' β₂ _ hrest
        exact ⟨u₁, u₂, n₁ + 1, n₂, rfl, by omega, .head hstep h₁, h₂⟩
      · obtain ⟨u₁, u₂, n₁, n₂, rfl, hcount, h₁, h₂⟩ := ih β₁ β₂' _ hrest
        exact ⟨u₁, u₂, n₁, n₂ + 1, rfl, by omega, h₁, .head hstep h₂⟩

/-- A rewriting step from a single nonterminal applies a rule for it at the root. -/
theorem produces_singleton_iff {g : ContextFreeGrammar T} {A : g.NT}
    {v : List (Symbol T g.NT)} :
    g.Produces [Symbol.nonterminal A] v ↔ ∃ r ∈ g.rules, r.input = A ∧ v = r.output := by
  constructor
  · rintro ⟨r, hr, hrew⟩
    obtain ⟨p, q, hsplit, rfl⟩ := hrew.exists_parts
    have hlen : p.length + (q.length + 1) = 1 := by
      simpa using congrArg List.length hsplit.symm
    obtain rfl : p = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : q = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [List.nil_append, List.append_nil] at hsplit ⊢
    exact ⟨r, hr, by simpa using hsplit.symm, rfl⟩
  · rintro ⟨r, hr, rfl, rfl⟩
    exact ⟨r, hr, by simpa using ContextFreeRule.rewrites_of_exists_parts r [] []⟩

/-! ## The terminals a grammar can produce -/

theorem mem_ruleTerminals {N : Type} {rules : List (ContextFreeRule T N)}
    {r : ContextFreeRule T N} {a : T} (hr : r ∈ rules)
    (ha : Symbol.terminal a ∈ r.output) : a ∈ ruleTerminals rules :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_filterMap.2 ⟨Symbol.terminal a, ha, rfl⟩⟩

/-- Every terminal of a derived string either was already there or comes from the
right-hand side of a rule. -/
theorem mem_ruleTerminals_of_derives {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r ∈ g.rules, r ∈ rules)
    {β u : List (Symbol T g.NT)} (h : g.Derives β u) {a : T}
    (ha : Symbol.terminal a ∈ u) :
    Symbol.terminal a ∈ β ∨ a ∈ ruleTerminals rules := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl ha
  | head hstep _ ih =>
    rcases ih with hmem | hterm
    · obtain ⟨r, hr, hrew⟩ := hstep
      obtain ⟨p, q, hsplit, hgamma⟩ := hrew.exists_parts
      rw [hgamma] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with (hp | hout) | hq
      · exact Or.inl (by rw [hsplit]; simp [hp])
      · exact Or.inr (mem_ruleTerminals (hrules r hr) hout)
      · exact Or.inl (by rw [hsplit]; simp [hq])
    · exact Or.inr hterm

/-- The words a grammar derives use only the terminals of its rules. -/
theorem mem_ruleTerminals_of_mem_language {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r ∈ g.rules, r ∈ rules)
    {w : List T} (hw : w ∈ g.language) {a : T} (ha : a ∈ w) :
    a ∈ ruleTerminals rules := by
  rcases mem_ruleTerminals_of_derives hrules ((g.mem_language_iff w).1 hw) (a := a)
    (List.mem_map_of_mem ha) with hmem | hterm
  · simp at hmem
  · exact hterm

/-! ## The transitions of the construction -/

theorem mem_transitions_ofRules_iff {N : Type} {initial : N}
    {rules : List (ContextFreeRule T N)} {alphabet : List T}
    {t : Transition Unit T (Symbol T N)} :
    t ∈ (ofRules initial rules alphabet).transitions ↔
      (∃ r ∈ rules, t = ruleTransition r) ∨ (∃ a ∈ alphabet, t = matchTransition a) := by
  simp [ofRules, List.mem_append, List.mem_map, eq_comm]

theorem ruleTransition_mem_transitions {N : Type} {initial : N}
    {rules : List (ContextFreeRule T N)} {alphabet : List T}
    {r : ContextFreeRule T N} (hr : r ∈ rules) :
    ruleTransition r ∈ (ofRules initial rules alphabet).transitions :=
  mem_transitions_ofRules_iff.2 (Or.inl ⟨r, hr, rfl⟩)

theorem matchTransition_mem_transitions {N : Type} {initial : N}
    {rules : List (ContextFreeRule T N)} {alphabet : List T} {a : T} (ha : a ∈ alphabet) :
    (matchTransition a : Transition Unit T (Symbol T N))
      ∈ (ofRules initial rules alphabet).transitions :=
  mem_transitions_ofRules_iff.2 (Or.inr ⟨a, ha, rfl⟩)

/-- Applying a rule's ε-move: the nonterminal on top of the stack is replaced by the
rule's right-hand side, and the head does not move. -/
theorem applies_ruleTransition {N : Type} {r : ContextFreeRule T N} {w : List T}
    {β : List (Symbol T N)} :
    (ruleTransition r).Applies (grammarConfig w (Symbol.nonterminal r.input :: β))
      (grammarConfig w (r.output ++ β)) :=
  { source := rfl
    target := rfl
    read := by simp [ruleTransition, grammarConfig]
    stack := ⟨β, by simp [ruleTransition, grammarConfig], by simp [ruleTransition,
      grammarConfig]⟩ }

/-- Matching a terminal: the head reads it and it is popped. -/
theorem applies_matchTransition {N : Type} {a : T} {w : List T} {β : List (Symbol T N)} :
    (matchTransition a).Applies (grammarConfig (a :: w) (Symbol.terminal a :: β))
      (grammarConfig w β) :=
  { source := rfl
    target := rfl
    read := by simp [matchTransition, grammarConfig]
    stack := ⟨β, by simp [matchTransition, grammarConfig], by simp [matchTransition,
      grammarConfig]⟩ }

/-! ## Forward inclusion: an accepting run is a derivation -/

/-- A run that empties the stack and reads all its input is a derivation of the word it
read from the sentential form it started on. -/
theorem derives_of_reaches {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} {alphabet : List T}
    (hrules : ∀ r ∈ rules, r ∈ g.rules)
    {c c' : Config Unit T (Symbol T g.NT)}
    (h : (ofRules g.initial rules alphabet).Reaches c c')
    (hinput : c'.input = []) (hstack : c'.stack = []) :
    g.Derives c.stack (c.input.map Symbol.terminal) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [hinput, hstack]
    exact Relation.ReflTransGen.refl
  | @head a b hstep _ ih =>
    obtain ⟨t, ht, happly⟩ := hstep
    obtain ⟨rest, hpop, hpush⟩ := happly.stack
    rcases mem_transitions_ofRules_iff.1 ht with ⟨r, hr, rfl⟩ | ⟨x, _, rfl⟩
    · have hread : a.input = b.input := by simpa [ruleTransition] using happly.read
      have hstep' : g.Produces a.stack b.stack := by
        refine ⟨r, hrules r hr, ?_⟩
        rw [show a.stack = [] ++ [Symbol.nonterminal r.input] ++ rest from by
            simpa [ruleTransition] using hpop,
          show b.stack = [] ++ r.output ++ rest from by simpa [ruleTransition] using hpush]
        exact ContextFreeRule.rewrites_of_exists_parts r [] rest
      rw [hread]
      exact hstep'.trans_derives ih
    · have hread : a.input = x :: b.input := by simpa [matchTransition] using happly.read
      have hstacka : a.stack = [Symbol.terminal x] ++ rest := by
        simpa [matchTransition] using hpop
      have hstackb : b.stack = rest := by simpa [matchTransition] using hpush
      rw [hread, hstacka, List.map_cons]
      rw [hstackb] at ih
      exact ih.append_left [Symbol.terminal x]

/-! ## Backward inclusion: a derivation is an accepting run -/

/-- Reading a word off the stack, one matching transition per letter. -/
theorem reaches_nil_of_map {N : Type} {initial : N} {rules : List (ContextFreeRule T N)}
    {alphabet : List T} {w : List T} (hw : ∀ a ∈ w, a ∈ alphabet) :
    (ofRules initial rules alphabet).Reaches
      (grammarConfig w (w.map Symbol.terminal)) (grammarConfig [] []) := by
  induction w with
  | nil => exact .refl
  | cons a w ih =>
    refine Relation.ReflTransGen.head
      ⟨matchTransition a, matchTransition_mem_transitions (hw a (by simp)), ?_⟩
      (ih fun b hb => hw b (by simp [hb]))
    simpa using applies_matchTransition (N := N) (a := a) (w := w)
      (β := w.map Symbol.terminal)

/-- The core of the backward inclusion: a derivation of a word from a sentential form `β`
is a run that reads the word with `β` on the stack and empties it. The recursion is on the
number of derivation steps, with an inner recursion on the stack: applying a rule consumes
a derivation step, matching a terminal shortens the stack. -/
theorem reaches_nil_of_derivesIn {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} {alphabet : List T}
    (hrules : ∀ r ∈ g.rules, r ∈ rules) :
    ∀ (n k : Nat), k ≤ n → ∀ (β : List (Symbol T g.NT)) (w : List T),
      DerivesIn g β (w.map Symbol.terminal) k → (∀ a ∈ w, a ∈ alphabet) →
      (ofRules g.initial rules alphabet).Reaches
        (grammarConfig w β) (grammarConfig [] []) := by
  intro n
  induction n with
  | zero =>
    intro k hk β w hderiv hw
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    cases hderiv
    exact reaches_nil_of_map hw
  | succ n ih =>
    have inner : ∀ (β : List (Symbol T g.NT)) (k : Nat) (w : List T), k ≤ n + 1 →
        DerivesIn g β (w.map Symbol.terminal) k → (∀ a ∈ w, a ∈ alphabet) →
        (ofRules g.initial rules alphabet).Reaches
          (grammarConfig w β) (grammarConfig [] []) := by
      intro β
      induction β with
      | nil =>
        intro k w _ hderiv _
        obtain rfl : w = [] := by
          simpa using eq_of_derivesIn_no_nonterminal hderiv (fun _ => by simp)
        exact Relation.ReflTransGen.refl
      | cons x β ihβ =>
        intro k w hk hderiv hw
        obtain ⟨u₁, u₂, k₁, k₂, hu, hcount, h₁, h₂⟩ :=
          derivesIn_append_split k [x] β (w.map Symbol.terminal)
            (by simpa using hderiv)
        obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.1 hu
        subst hw₂
        cases x with
        | terminal a =>
          have hu₁ : u₁ = [Symbol.terminal a] :=
            eq_of_derivesIn_no_nonterminal h₁ (fun _ => by simp)
          rw [hu₁] at hw₁
          obtain rfl : w₁ = [a] := by
            rcases w₁ with _ | ⟨b, w₁⟩
            · simp at hw₁
            · rcases w₁ with _ | ⟨c, w₁⟩
              · simpa using hw₁
              · simp at hw₁
          simp only [List.singleton_append]
          refine Relation.ReflTransGen.head (b := grammarConfig w₂ β)
            ⟨matchTransition a,
              matchTransition_mem_transitions (hw a (by simp)), ?_⟩ ?_
          · exact applies_matchTransition
          · exact ihβ k₂ w₂ (by omega) h₂ fun b hb => hw b (by simp [hb])
        | nonterminal A =>
          cases k₁ with
          | zero =>
            rw [derivesIn_zero_iff.1 h₁] at hw₁
            simp at hw₁
          | succ k₁' =>
            cases h₁ with
            | head hprod hrest =>
              obtain ⟨r, hr, rfl, rfl⟩ := produces_singleton_iff.1 hprod
              have hrest' : DerivesIn g r.output (w₁.map Symbol.terminal) k₁' := by
                rw [hw₁]; exact hrest
              refine Relation.ReflTransGen.head
                (b := grammarConfig (w₁ ++ w₂) (r.output ++ β))
                ⟨ruleTransition r, ruleTransition_mem_transitions (hrules r hr), ?_⟩ ?_
              · exact applies_ruleTransition
              · refine ih (k₁' + k₂) (by omega) (r.output ++ β) (w₁ ++ w₂) ?_ hw
                rw [List.map_append]
                exact derivesIn_combine hrest' h₂
    intro k hk β w hderiv hw
    exact inner β k w hk hderiv hw

/-! ## The language of the construction -/

/-- The pushdown automaton built from a list presenting a grammar's rules accepts, by
empty stack, exactly the language the grammar generates. -/
theorem languageByEmptyStack_ofRules {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} {alphabet : List T}
    (hforward : ∀ r ∈ rules, r ∈ g.rules) (hbackward : ∀ r ∈ g.rules, r ∈ rules)
    (halphabet : ∀ a ∈ ruleTerminals rules, a ∈ alphabet) :
    (ofRules g.initial rules alphabet).languageByEmptyStack = g.language := by
  ext w
  constructor
  · rintro ⟨c, hreaches, hread, hstack⟩
    have := derives_of_reaches hforward hreaches hread hstack
    simpa [ofRules, Machine.initial, ContextFreeGrammar.mem_language_iff] using this
  · intro hw
    have hterm : ∀ a ∈ w, a ∈ alphabet := fun a ha =>
      halphabet a (mem_ruleTerminals_of_mem_language hbackward hw ha)
    obtain ⟨n, hn⟩ := derivesIn_iff.1 hw
    refine ⟨grammarConfig [] [], ?_, rfl, rfl⟩
    simpa [Machine.initial, ofRules, grammarConfig] using
      reaches_nil_of_derivesIn (alphabet := alphabet) hbackward n n le_rfl
        [Symbol.nonterminal g.initial] w hn hterm

/-- The canonical pushdown automaton of a Mathlib context-free grammar accepts, by empty
stack, exactly the grammar's language. -/
theorem languageByEmptyStack_ofGrammar (g : ContextFreeGrammar T) :
    (ofGrammar g).languageByEmptyStack = g.language :=
  languageByEmptyStack_ofRules (fun _ hr => Finset.mem_toList.1 hr)
    (fun _ hr => Finset.mem_toList.2 hr) fun _ ha => ha

end Silmaril.Proofs.Computability.Pushdown
