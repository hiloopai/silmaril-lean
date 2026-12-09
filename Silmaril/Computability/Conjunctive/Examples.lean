module

public import Silmaril.Computability.Conjunctive.Thms
public import Silmaril.Semantics.Accept.Grammar.Thms

/-!
# Worked conjunctive grammars

* `agree` has a rule with **two** conjuncts that demand the same word by different routes,
  and `agree_derives` derives `a a` along it.
* `conflict_not_derives` is the point of conjunction: a rule whose two conjuncts demand
  different letters derives *nothing*, so conjunction genuinely restricts rather than
  decorating.
* `vacuousGrammar_derives` is the empty conjunction, which derives every word.
* `nestedConj` carries the context-free grammar `S → a S b | ε` through the embedding and
  composes with that topic's proved `Accept.Grammar.lang_nested`, so the conjunctive
  grammar's language is exactly the words `aⁿbⁿ`.
-/

@[expose] public section

namespace Silmaril.Computability.Conjunctive.Examples

open Silmaril.Computability.Conjunctive

/-- The two-letter alphabet of these examples. -/
inductive Letter where
  /-- The first letter. -/
  | a
  /-- The second letter. -/
  | b
  deriving DecidableEq, Repr

/-- Two nonterminals: the start symbol and a helper that spells `a a`. -/
inductive NT where
  /-- The start symbol. -/
  | S
  /-- A helper nonterminal. -/
  | X
  deriving DecidableEq, Repr

/-! ## A rule with two conjuncts

`S → (a a) & X` with `X → a a`: both conjuncts must derive the *same* word, by different
routes. -/

/-- `S → (a a) & X`. -/
def agreeStart : Rule Letter NT :=
  { input := .S
    conjuncts := [[.terminal .a, .terminal .a], [.nonterminal .X]] }

/-- `X → a a`. -/
def agreeHelper : Rule Letter NT :=
  { input := .X, conjuncts := [[.terminal .a, .terminal .a]] }

/-- The grammar with those two rules. -/
@[reducible] def agree : Grammar Letter :=
  { NT := NT, initial := .S, rules := [agreeStart, agreeHelper] }

/-- `a a` is derived, with both conjuncts of the start rule satisfied by the same word. -/
theorem agree_derives : [Letter.a, .a] ∈ agree.language := by
  show DerivesWith agree.rules [Symbol.nonterminal NT.S] [Letter.a, .a]
  have hword : DerivesWith agree.rules
      [Symbol.terminal Letter.a, Symbol.terminal .a] [Letter.a, .a] :=
    derivesWith_map_terminal _ [Letter.a, .a]
  have hX : DerivesWith agree.rules [Symbol.nonterminal NT.X] [Letter.a, .a] := by
    refine DerivesWith.nonterminal (r := agreeHelper) (w₁ := [Letter.a, .a]) (w₂ := [])
      (β := []) (by decide) rfl ?_ .nil
    intro α hα
    obtain rfl : α = [Symbol.terminal Letter.a, Symbol.terminal .a] :=
      List.mem_singleton.1 hα
    exact hword
  refine DerivesWith.nonterminal (r := agreeStart) (w₁ := [Letter.a, .a]) (w₂ := [])
    (β := []) (by decide) rfl ?_ .nil
  intro α hα
  rcases List.mem_cons.1 hα with rfl | hα
  · exact hword
  · obtain rfl : α = [Symbol.nonterminal NT.X] := List.mem_singleton.1 hα
    exact hX

/-! ## Conjunction restricts

A rule whose two conjuncts demand different single letters is unsatisfiable: both must
derive one and the same word. -/

/-- `S → a & b`. -/
def conflictStart : Rule Letter NT :=
  { input := .S, conjuncts := [[.terminal .a], [.terminal .b]] }

/-- The grammar with that one rule. -/
@[reducible] def conflict : Grammar Letter :=
  { NT := NT, initial := .S, rules := [conflictStart] }

/-- **Conjunction genuinely restricts**: nothing at all is derived from `S`, because the
two conjuncts would have to derive the same word while demanding different letters. -/
theorem conflict_not_derives (w : List Letter) :
    ¬ DerivesWith conflict.rules [Symbol.nonterminal NT.S] w := by
  intro h
  cases h with
  | @nonterminal _ r hr _ _ _ _ hconj _ =>
    obtain rfl : r = conflictStart := List.mem_singleton.1 hr
    have ha := eq_of_derivesWith_singleton_terminal
      (hconj [Symbol.terminal Letter.a] (by decide))
    have hb := eq_of_derivesWith_singleton_terminal
      (hconj [Symbol.terminal Letter.b] (by decide))
    rw [ha] at hb
    simp at hb

/-- No word at all is in its language. -/
theorem conflict_not_mem_language (w : List Letter) : w ∉ conflict.language :=
  conflict_not_derives w

/-! ## The empty conjunction

The grammar-side counterpart of the empty universal branching group of
`Silmaril.Computability.Pushdown.Alternating`. -/

/-- `S → ` with no conjuncts at all: the empty intersection. -/
def vacuousRule : Rule Letter NT := { input := .S, conjuncts := [] }

/-- A grammar whose only rule has no conjuncts. -/
@[reducible] def vacuousGrammar : Grammar Letter :=
  { NT := NT, initial := .S, rules := [vacuousRule] }

/-- The empty intersection: every word is derived, with no obligation discharged. -/
theorem vacuousGrammar_derives (w : List Letter) : w ∈ vacuousGrammar.language := by
  show DerivesWith vacuousGrammar.rules [Symbol.nonterminal NT.S] w
  exact derivesWith_of_conjuncts_nil (r := vacuousRule) (by decide) rfl w

/-- …so it is not `Proper`: Okhotin's restriction is exactly what rules this out. -/
theorem vacuousGrammar_not_proper : ¬ vacuousGrammar.Proper := fun h =>
  h vacuousRule (by decide) rfl

/-! ## A conjunctive grammar for `aⁿbⁿ`

Through the embedding, from the context-free grammar `S → a S b | ε` of
`Silmaril.Accept.Grammar`, whose language is already proved there to be `aⁿbⁿ`. -/

/-- The rules of `S → a S b | ε` as a list. -/
def nestedRules : List (ContextFreeRule Letter Unit) :=
  [Accept.Grammar.nestedStep .a .b, Accept.Grammar.nestedStop]

/-- The conjunctive grammar of those rules: one conjunct per rule. -/
def nestedConj : Grammar Letter := ofContextFreeRules () nestedRules

/-- It is in the one-conjunct fragment, by construction. -/
theorem nestedConj_oneConjunct : nestedConj.OneConjunct :=
  oneConjunct_ofContextFreeRules _ _

/-- **The embedding at work**: the conjunctive grammar generates exactly the words
`aⁿbⁿ`, inherited from the context-free grammar through `language_ofContextFreeRules` and
that topic's `lang_nested`. -/
theorem language_nestedConj :
    nestedConj.language = Accept.Grammar.nestedLang Letter.a .b :=
  (language_ofContextFreeRules (g := Accept.Grammar.nested Letter.a .b)
    (by decide) (by decide)).trans (Accept.Grammar.lang_nested Letter.a .b)

/-- Context-freeness is not lost, by the fragment characterization. -/
theorem isContextFree_nestedConj :
    Language.IsContextFree (Accept.Grammar.nestedLang Letter.a .b) :=
  language_nestedConj ▸ isContextFree_language_of_oneConjunct nestedConj_oneConjunct

end Silmaril.Computability.Conjunctive.Examples
