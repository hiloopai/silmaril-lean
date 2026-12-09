module

public import Silmaril.Computability.Pushdown.Grammar.Thms
public import Silmaril.Semantics.Accept.Grammar.Thms

/-!
# Worked pushdown automata

Two small machines over a two-letter alphabet.

* `pairTransition` is a generalized transition: it consumes two stack symbols in one step
  and pushes one. A classical pushdown transition pops a single symbol, so this step is
  not one of those; the checks below run it.
* `nestedPda` is the automaton the grammar bridge builds from `Silmaril.Accept.Grammar.nested`,
  the grammar `S → a S b | ε`. Composing the bridge with that topic's
  `Accept.Grammar.lang_nested` gives `languageByEmptyStack_nestedPda`: the automaton
  accepts exactly the words `aⁿbⁿ`, as a set of words and not as "whatever the grammar
  derives".
* `nested_mem_nestedLang` *proves* a membership in that language by running the automaton
  on an exhibited witness and checking it by computation — the point of having finite
  witnesses. No derivation is written down.
-/

@[expose] public section

namespace Silmaril.Computability.Pushdown.Examples

open Silmaril.Computability.Pushdown

/-- The two-letter alphabet of these examples. -/
inductive Letter where
  /-- The opening letter. -/
  | a
  /-- The closing letter. -/
  | b
  deriving DecidableEq, Repr

/-! ## A generalized transition

`pop` and `push` are arbitrary words, so one step can replace a multi-symbol top of stack.
-/

/-- An ε-move that consumes two `a`s from the top of the stack and pushes one `b`. -/
def pairTransition : Transition Unit Letter Letter :=
  { source := (), read := none, pop := [.a, .a], target := (), push := [.b] }

/-- It applies when two `a`s are on top, leaving what is below untouched. -/
example : pairTransition.apply? ⟨(), [], [.a, .a, .b]⟩ = some ⟨(), [], [.b, .b]⟩ := by
  decide

/-- It does not apply when only one `a` is on top: the whole of `pop` must match. -/
example : pairTransition.apply? ⟨(), [], [.a, .b]⟩ = none := by decide

/-- Being an ε-move, it does not advance the head. -/
example : pairTransition.apply? ⟨(), [.a], [.a, .a]⟩ = some ⟨(), [.a], [.b]⟩ := by decide

/-! ## The grammar `S → a S b | ε` and its automaton

The grammar is `Silmaril.Accept.Grammar.nested Letter.a Letter.b`, whose language is
*proved* to be the words `aⁿbⁿ` in that topic (`Accept.Grammar.lang_nested`). -/

/-- The rules of `S → a S b | ε` as a list, which is what the runnable construction
takes. -/
def nestedRules : List (ContextFreeRule Letter Unit) :=
  [Accept.Grammar.nestedStep .a .b, Accept.Grammar.nestedStop]

/-- The pushdown automaton of that grammar: one control state, the sentential form on the
stack, acceptance by empty stack. -/
def nestedPda : Machine Unit Letter (Symbol Letter Unit) :=
  ofRules () nestedRules [.a, .b]

/-- The grammar bridge at this grammar: the automaton accepts exactly the language the
grammar generates. -/
theorem languageByEmptyStack_nestedPda_eq_language :
    nestedPda.languageByEmptyStack = (Accept.Grammar.nested Letter.a Letter.b).language :=
  languageByEmptyStack_ofRules (g := Accept.Grammar.nested Letter.a Letter.b)
    (by decide) (by decide) (by decide)

/-- **The automaton accepts exactly `{aⁿbⁿ}`**: the bridge composed with the proved
language of the grammar. This is a statement about a set of words, with no grammar left
in it. -/
theorem languageByEmptyStack_nestedPda :
    nestedPda.languageByEmptyStack = Accept.Grammar.nestedLang Letter.a Letter.b :=
  languageByEmptyStack_nestedPda_eq_language.trans
    (Accept.Grammar.lang_nested Letter.a Letter.b)

/-- A witness run on `a a b b`: expand, match `a`, expand, match `a`, finish, match `b`,
match `b`. -/
def nestedWitness : List (Transition Unit Letter (Symbol Letter Unit)) :=
  [ruleTransition (Accept.Grammar.nestedStep .a .b), matchTransition .a,
    ruleTransition (Accept.Grammar.nestedStep .a .b), matchTransition .a,
    ruleTransition Accept.Grammar.nestedStop, matchTransition .b, matchTransition .b]

/-- The witness replays from the initial configuration to the empty one. -/
example :
    replay nestedWitness (nestedPda.initial [.a, .a, .b, .b]) = some ⟨(), [], []⟩ := by
  decide

/-- Checked by computation: the witness is a run of `nestedPda` and it accepts. -/
example : nestedPda.acceptsWith Machine.emptyStackCheck [.a, .a, .b, .b] nestedWitness
    = true := by decide

/-- The same witness does not accept `a b`. This is a fact about *this* witness, not a
rejection of `a b`: no decision procedure for the accepted language is proved here. -/
example : nestedPda.acceptsWith Machine.emptyStackCheck [.a, .b] nestedWitness
    = false := by decide

/-- A witness for the empty word: one `S → ε` step and nothing to read. -/
example : nestedPda.acceptsWith Machine.emptyStackCheck []
    [ruleTransition Accept.Grammar.nestedStop] = true := by decide

/-- `a a b b` is accepted, from the checked witness. -/
theorem nested_mem_languageByEmptyStack :
    [Letter.a, .a, .b, .b] ∈ nestedPda.languageByEmptyStack :=
  Machine.mem_languageByEmptyStack_of_acceptsWith (ts := nestedWitness) (by decide)

/-- …and therefore `a a b b` is one of the words `aⁿbⁿ`. The derivation is never written
down: the automaton's witness run is checked by computation, and the bridge together with
the grammar's proved language carries it over. -/
theorem nested_mem_nestedLang :
    [Letter.a, .a, .b, .b] ∈ Accept.Grammar.nestedLang Letter.a Letter.b :=
  languageByEmptyStack_nestedPda ▸ nested_mem_languageByEmptyStack

/-- The empty word, by the same route. -/
theorem nil_mem_nestedLang :
    ([] : List Letter) ∈ Accept.Grammar.nestedLang Letter.a Letter.b :=
  languageByEmptyStack_nestedPda ▸
    Machine.mem_languageByEmptyStack_of_acceptsWith
      (ts := [ruleTransition Accept.Grammar.nestedStop]) (by decide)

/-! ## The finite-control bound

The bound of `Thms.Machine.state_mem_controlStates_of_initial` applied to this machine:
every state a run visits is one of the list the machine computes. -/

example {w : List Letter} {c : Config Unit Letter (Symbol Letter Unit)}
    (h : nestedPda.Reaches (nestedPda.initial w) c) : c.state ∈ nestedPda.controlStates :=
  Machine.state_mem_controlStates_of_initial h

example {w : List Letter} {c : Config Unit Letter (Symbol Letter Unit)}
    (h : nestedPda.Reaches (nestedPda.initial w) c) :
    ∀ x ∈ c.stack, x ∈ nestedPda.stackSymbols :=
  Machine.stack_subset_stackSymbols_of_initial h

end Silmaril.Computability.Pushdown.Examples
