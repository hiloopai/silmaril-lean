module

public import Mathlib.Computability.ContextFreeGrammar
public import Silmaril.Computability.Pushdown.Defs

/-!
# The pushdown automaton of a context-free grammar

This is the "top-down" construction: the automaton keeps a sentential form on its stack,
rewrites the nonterminal on top by an ε-move that applies a rule, and matches a terminal
on top against the input by reading it. It has **one** control state, so it uses no finite
control at all, and accepts **by empty stack**. The construction is Hopcroft and Ullman
(*Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979,
Theorem 5.3): a pushdown automaton that simulates the leftmost derivations of the grammar.

`ofRules initial rules alphabet` is the construction as a computable definition over plain
lists, so a concrete grammar yields a machine that runs and whose witness runs can be
checked by computation. `Thms.languageByEmptyStack_ofRules` proves its accepted language
is exactly `g.language` for any list presenting `g`'s rules over an alphabet covering their
terminals, and `Thms.languageByEmptyStack_ofGrammar` specializes that to the canonical
reading `ofGrammar g` of a Mathlib `ContextFreeGrammar` (noncomputable only because
`Finset.toList` is). Nothing about the automaton's semantics is assumed: the transitions
are data, acceptance is the one in `Silmaril.Computability.Pushdown.Defs`, and the equality
of the two languages is proved from both.

## Counted derivations

`DerivesIn g u v n` is `g.Derives u v` with the number of rewriting steps recorded. It is
needed because the proof of the backward inclusion recurses on the length of a derivation
while the stack it tracks grows; `Thms.derivesIn_iff` proves it presents `Derives`.

## The terminal alphabet

The automaton needs one reading transition per terminal it may match, so its control must
be finite even when the terminal type `T` is not. `ruleTerminals rules` is the list of
terminals occurring on a right-hand side, and `Thms.mem_ruleTerminals_of_derives` shows
those are all the terminals a derived word can contain, so nothing is lost. A larger
`alphabet` is permitted and changes no language.
-/

@[expose] public section

namespace Silmaril.Computability.Pushdown

universe u

variable {T : Type u}

/-! ## Counted derivations -/

/-- `DerivesIn g u v n`: the grammar `g` rewrites `u` to `v` in exactly `n` steps, the
first one first. -/
inductive DerivesIn (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List (Symbol T g.NT) → Nat → Prop
  /-- No steps. -/
  | refl (u : List (Symbol T g.NT)) : DerivesIn g u u 0
  /-- One step, then the rest. -/
  | head {u v w : List (Symbol T g.NT)} {n : Nat} (huv : g.Produces u v)
      (hvw : DerivesIn g v w n) : DerivesIn g u w (n + 1)

/-! ## The construction -/

/-- The terminals on the right-hand side of some rule in `rules`: every terminal those
rules can put into a word. -/
def ruleTerminals {N : Type} (rules : List (ContextFreeRule T N)) : List T :=
  rules.flatMap fun r =>
    r.output.filterMap fun
      | .terminal a => some a
      | .nonterminal _ => none

/-- The ε-move that applies the rule `r`: pop its nonterminal off the stack, push its
right-hand side. The head does not advance. -/
def ruleTransition {N : Type} (r : ContextFreeRule T N) : Transition Unit T (Symbol T N) :=
  { source := ()
    read := none
    pop := [Symbol.nonterminal r.input]
    target := ()
    push := r.output }

/-- The move that matches the terminal `a` on top of the stack against the input: read one
`a` and pop it. Nothing is pushed. -/
def matchTransition {N : Type} (a : T) : Transition Unit T (Symbol T N) :=
  { source := ()
    read := some a
    pop := [Symbol.terminal a]
    target := ()
    push := [] }

/-- The one-state pushdown automaton of a rule list: its stack holds a sentential form,
top of stack leftmost, starting from `initial`. It accepts by empty stack
(`Machine.languageByEmptyStack`), and `Thms.languageByEmptyStack_ofRules` proves that
language is the one the rules generate. -/
def ofRules {N : Type} (initial : N) (rules : List (ContextFreeRule T N))
    (alphabet : List T) : Machine Unit T (Symbol T N) :=
  { start := ()
    initialStack := [Symbol.nonterminal initial]
    transitions := rules.map ruleTransition ++ alphabet.map matchTransition }

/-- The terminals on the right-hand side of some rule of `g`. -/
noncomputable def grammarTerminals (g : ContextFreeGrammar T) : List T :=
  ruleTerminals g.rules.toList

/-- The canonical pushdown automaton of a Mathlib context-free grammar: `ofRules` over its
rules and the terminals they mention. It is noncomputable only because `Finset.toList` is;
`ofRules` is the computable construction, and
`Thms.languageByEmptyStack_ofRules` applies to any list presenting `g.rules`. -/
noncomputable def ofGrammar (g : ContextFreeGrammar T) : Machine Unit T (Symbol T g.NT) :=
  ofRules g.initial g.rules.toList (grammarTerminals g)

/-- The configuration of a one-state grammar automaton with `w` unread and the sentential
form `β` on the stack. -/
def grammarConfig {N : Type} (w : List T) (β : List (Symbol T N)) :
    Config Unit T (Symbol T N) :=
  { state := (), input := w, stack := β }

end Silmaril.Computability.Pushdown
