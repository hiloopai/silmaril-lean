module

public import Silmaril.Computability.Pushdown.Alternating.Thms
public import Silmaril.Computability.Pushdown.Examples

/-!
# Worked alternating pushdown automata

* `both` branches universally into two independent checks of the same word, and
  `aa_mem_languageByFinalState` accepts `a a` by an exhibited proof tree with two
  children, checked by computation.
* `deadEnd_not_accepts` and `universalDeadEnd_not_accepts` are the two rejection
  conventions: an existential dead end rejects, and a universal dead end rejects too —
  it is *not* vacuously satisfied. `vacuous_accepts` is the one vacuous acceptance in the
  model, an explicit universal group with no members.
* `languageByEmptyStack_nestedPda` carries the context-free automaton of
  `Silmaril.Computability.Pushdown.Examples` through the conservative embedding: read as an
  alternating machine, with its alternation unused, it still accepts exactly `aⁿbⁿ`.
-/

@[expose] public section

namespace Silmaril.Computability.Pushdown.Alternating.Examples

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pushdown.Alternating (Universal Tree)

/-- The one-letter alphabet of the first example, with a second letter nothing reads. -/
inductive Letter where
  /-- The letter both branches read. -/
  | a
  /-- A letter no transition reads, used for the dead-end examples. -/
  | b
  deriving DecidableEq, Repr

/-- The control states: a start state that branches universally, and the two branches. -/
inductive St where
  /-- The state the universal group is taken at. -/
  | start
  /-- The left branch. -/
  | left
  /-- The right branch. -/
  | right
  deriving DecidableEq, Repr

/-! ## A genuine universal branch

From `start` the machine must accept along *both* members of its one group: each branch
then reads the whole word on its own. The input is not divided — both branches see
`a a`. -/

/-- The ε-move into the left branch. -/
def toLeft : Transition St Letter Unit :=
  { source := .start, read := none, pop := [], target := .left, push := [] }

/-- The ε-move into the right branch. -/
def toRight : Transition St Letter Unit :=
  { source := .start, read := none, pop := [], target := .right, push := [] }

/-- The left branch reads one `a`. -/
def readLeft : Transition St Letter Unit :=
  { source := .left, read := some .a, pop := [], target := .left, push := [] }

/-- The right branch reads one `a`. -/
def readRight : Transition St Letter Unit :=
  { source := .right, read := some .a, pop := [], target := .right, push := [] }

/-- The universal branching group at `start`: both branches at once. -/
def split : Universal St Letter Unit := ⟨.start, [toLeft, toRight]⟩

/-- A machine that branches universally at `start` into two branches, each of which reads
`a`s. -/
def both : Alternating.Machine St Letter Unit :=
  { start := .start
    initialStack := []
    existential := [readLeft, readRight]
    universal := [split] }

/-- The Boolean final condition: the word is read and the machine is in one of the two
branches. -/
def branchCheck (c : Config St Letter Unit) : Bool :=
  c.input.isEmpty && (c.state == St.left || c.state == St.right)

theorem branchCheck_eq_true_iff {c : Config St Letter Unit} :
    branchCheck c = true ↔ Config.FinalState {St.left, St.right} c := by
  simp [branchCheck, Config.FinalState, Config.Read, Set.mem_insert_iff]

/-- The acceptance proof tree for `a a`: branch universally, then read both `a`s down each
branch. It has one child per member of `split`, in the order `split` lists them. -/
def splitTree : Tree St Letter Unit :=
  .universal split
    [.existential readLeft (.existential readLeft .leaf),
      .existential readRight (.existential readRight .leaf)]

/-- Checked by computation: the tree is a proof tree of `both` for `a a`. -/
example : both.acceptsWith branchCheck [.a, .a] splitTree = true := by decide

/-- A child in the wrong order does not check: the tree must match the group member by
member. -/
example :
    both.acceptsWith branchCheck [.a, .a]
      (.universal split
        [.existential readRight (.existential readRight .leaf),
          .existential readLeft (.existential readLeft .leaf)]) = false := by decide

/-- A tree missing one child does not check: a universal node may not drop a member. -/
example :
    both.acceptsWith branchCheck [.a, .a]
      (.universal split [.existential readLeft (.existential readLeft .leaf)])
      = false := by decide

/-- `a a` is accepted by final state, from the checked tree. Both branches read the whole
word. -/
theorem aa_mem_languageByFinalState :
    [Letter.a, .a] ∈ both.languageByFinalState {St.left, St.right} :=
  Alternating.Machine.Accepts.mono (fun _ hc => branchCheck_eq_true_iff.1 hc)
    (Alternating.accepts_of_check splitTree _ (by decide))

/-! ## The vacuous universal branch

A group with no members accepts at its source outright. This is the only vacuous
acceptance in the model. -/

/-- A machine whose only move is an empty universal group at `start`. -/
def vacuous : Alternating.Machine St Letter Unit :=
  { start := .start
    initialStack := []
    existential := []
    universal := [⟨.start, []⟩] }

/-- The empty group accepts whatever the final condition, with input still unread and a
nonempty stack: the obligations are empty. -/
theorem vacuous_accepts (c : Config St Letter Unit) (h : c.state = St.start)
    (accept : Config St Letter Unit → Prop) : vacuous.Accepts accept c :=
  Alternating.Machine.accepts_of_mem_universal_nil (q := St.start) (by simp [vacuous]) h.symm

/-- Checked by computation: the one-node tree for the empty group checks even though the
word is not read. -/
example :
    Tree.check vacuous branchCheck (.universal ⟨.start, []⟩ [])
      ⟨.start, [.a], []⟩ = true := by decide

/-! ## Dead ends reject

Neither kind of dead end accepts. For the universal one this is the substantive case: the
model has no implicit group, so "every member applies" is never reached vacuously at a
state without an explicit empty group. -/

/-- An existential dead end: in the left branch with a `b` at the head, nothing applies and
the word is not read. Both "nothing applies" obligations are checked by computation. -/
theorem deadEnd_not_accepts :
    ¬ both.Accepts (Config.FinalState {St.left, St.right}) ⟨.left, [.b], []⟩ :=
  Alternating.Machine.not_accepts_of_apply?_eq_none
    (by simp [Config.FinalState, Config.Read]) (by decide) (by decide)

/-- The one member of the group of `stuck`: it reads an `a`. -/
def needsA : Transition St Letter Unit :=
  { source := .start, read := some .a, pop := [], target := .left, push := [] }

/-- A machine whose only move at `start` is a universal group with one member that cannot
apply once the word is read. -/
def stuck : Alternating.Machine St Letter Unit :=
  { start := .start
    initialStack := []
    existential := []
    universal := [⟨.start, [needsA]⟩] }

/-- **A universal dead end rejects.** With the word already read, the group's single member
cannot apply, so the group is unusable rather than vacuously satisfied. Contrast
`vacuous_accepts`: only an explicit group with no members accepts vacuously. -/
theorem universalDeadEnd_not_accepts :
    ¬ stuck.Accepts (Config.FinalState {St.left, St.right}) ⟨.start, [], []⟩ :=
  Alternating.Machine.not_accepts_of_apply?_eq_none
    (by simp [Config.FinalState, Config.Read]) (by decide) (by decide)

/-! ## The conservative embedding at a context-free automaton

The one-state automaton of the grammar `S → a S b | ε`, from
`Silmaril.Computability.Pushdown.Examples`, read as an alternating machine with its
alternation unused. The embedding changes no acceptance, so it still accepts exactly the
words `aⁿbⁿ`. -/

/-- The alternating reading of the grammar's automaton. -/
def nestedApda :
    Alternating.Machine Unit Pushdown.Examples.Letter
      (Symbol Pushdown.Examples.Letter Unit) :=
  Alternating.Machine.ofNondeterministic Pushdown.Examples.nestedPda

/-- **The embedding at work**: the alternating machine accepts exactly `aⁿbⁿ`, inherited
from the nondeterministic automaton through
`Machine.languageByEmptyStack_ofNondeterministic` and the grammar bridge. -/
theorem languageByEmptyStack_nestedApda :
    nestedApda.languageByEmptyStack
      = Accept.Grammar.nestedLang Pushdown.Examples.Letter.a .b :=
  (Alternating.Machine.languageByEmptyStack_ofNondeterministic _).trans
    Pushdown.Examples.languageByEmptyStack_nestedPda

/-- The base slice's witness run on `a a b b`, read as a chain of existential nodes and
checked by computation. -/
def nestedTree : Tree Unit Pushdown.Examples.Letter (Symbol Pushdown.Examples.Letter Unit) :=
  Pushdown.Examples.nestedWitness.foldr Tree.existential .leaf

example :
    nestedApda.acceptsWith Pushdown.Machine.emptyStackCheck [.a, .a, .b, .b] nestedTree
      = true := by decide

/-- …so `a a b b` is one of the words `aⁿbⁿ`, now through the alternating machine. -/
theorem nested_mem_nestedLang :
    [Pushdown.Examples.Letter.a, .a, .b, .b]
      ∈ Accept.Grammar.nestedLang Pushdown.Examples.Letter.a .b :=
  languageByEmptyStack_nestedApda ▸
    Alternating.Machine.mem_languageByEmptyStack_of_acceptsWith (τ := nestedTree) (by decide)

end Silmaril.Computability.Pushdown.Alternating.Examples
