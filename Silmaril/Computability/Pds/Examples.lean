module

public import Silmaril.Computability.Pds.Thms

/-!
# A worked reduction

`both` is an alternating pushdown automaton that branches universally into two branches,
each of which reads the whole word. Every one of its transitions pops a single stack symbol,
so `PopsOne both` holds and the reduction applies.

* `rules_length_both` is a *checked* count of the compiled system's rules for the word
  `a a`, against the bound `length_rules_le` gives.
* `reaches_both` is the end-to-end chain: a proof tree checked by computation gives
  acceptance in the automaton, and the reduction turns that into reachability in the
  compiled alternating pushdown system — with no input and no read labels.
* `not_reaches_emptyStack` is a rejection, through the fact that a system whose every rule
  pops a symbol can do nothing on an empty stack.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Examples

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds

/-- The input alphabet. -/
inductive Letter where
  /-- The letter both branches read. -/
  | a
  /-- A letter no transition reads. -/
  | b
  deriving DecidableEq, Repr

/-- The one stack symbol; every transition pops it and pushes it back. -/
inductive Sym where
  /-- The only stack symbol. -/
  | X
  deriving DecidableEq, Repr

/-- The control states. -/
inductive St where
  /-- The state the universal group is taken at. -/
  | start
  /-- The left branch. -/
  | left
  /-- The right branch. -/
  | right
  deriving DecidableEq, Repr

/-- The ε-move into the left branch. -/
def toLeft : Transition St Letter Sym :=
  { source := .start, read := none, pop := [.X], target := .left, push := [.X] }

/-- The ε-move into the right branch. -/
def toRight : Transition St Letter Sym :=
  { source := .start, read := none, pop := [.X], target := .right, push := [.X] }

/-- The left branch reads one `a`. -/
def readLeft : Transition St Letter Sym :=
  { source := .left, read := some .a, pop := [.X], target := .left, push := [.X] }

/-- The right branch reads one `a`. -/
def readRight : Transition St Letter Sym :=
  { source := .right, read := some .a, pop := [.X], target := .right, push := [.X] }

/-- The universal branching group at `start`. -/
def split : Alternating.Universal St Letter Sym := ⟨.start, [toLeft, toRight]⟩

/-- The automaton: branch universally at `start`, then read `a`s down each branch. Every
transition pops exactly one symbol. -/
@[reducible] def both : Alternating.Machine St Letter Sym :=
  { start := .start
    initialStack := [.X]
    existential := [readLeft, readRight]
    universal := [split] }

/-- Every transition pops one stack symbol, so the reduction applies. -/
theorem popsOne_both : PopsOne both := by
  intro t ht
  simp only [Alternating.Machine.transitions, split, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨Sym.X, rfl⟩

/-! ## The compiled system and its size -/

/-- The word the reduction is run for. -/
def word : List Letter := [.a, .a]

/-! Checked by computation: the compiled system has seven rules — three at each of the
positions `0` and `1` (two reading transitions and the ε-group), and one at position `2`,
where no reading transition survives but the ε-group still does. -/

example : (ofMachine both word).rules.length = 7 := by decide

/-- …within the bound, which allows one rule per transition or group and per position. -/
example : (ofMachine both word).rules.length ≤
    (word.length + 1) * (both.existential.length + both.universal.length) :=
  length_rules_le both word

/-! Checked by computation: no rule mentions a position above `word.length`. -/

example : ((ofMachine both word).rules.all fun r =>
    r.source.2 ≤ word.length && r.targets.all fun tg =>
      tg.location.2 ≤ word.length) = true := by decide

/-! ## Acceptance, by a checked tree, and then reachability -/

/-- The Boolean final condition: the word is read and the machine is in one of the
branches. -/
def branchCheck (c : Pushdown.Config St Letter Sym) : Bool :=
  c.input.isEmpty && (c.state == St.left || c.state == St.right)

theorem branchCheck_eq_true_iff {c : Pushdown.Config St Letter Sym} :
    branchCheck c = true ↔ Config.FinalState {St.left, St.right} c := by
  simp [branchCheck, Config.FinalState, Config.Read, Set.mem_insert_iff]

/-- The acceptance proof tree for `a a`: branch universally, then read both letters down
each branch. -/
def splitTree : Alternating.Tree St Letter Sym :=
  .universal split
    [.existential readLeft (.existential readLeft .leaf),
      .existential readRight (.existential readRight .leaf)]

/-- Checked by computation: the tree is an acceptance proof tree of `both` for `a a`. -/
example : both.acceptsWith branchCheck word splitTree = true := by decide

/-- The automaton accepts `a a` with the whole word read on both branches. -/
theorem acceptsWith_both :
    both.AcceptsWith (Config.FinalState {St.left, St.right}) word :=
  Alternating.Machine.Accepts.mono (fun _ hc => branchCheck_eq_true_iff.1 hc)
    (Alternating.accepts_of_check splitTree _ (by decide))

/-- **The reduction end to end**: the compiled alternating pushdown system reaches its
target set from the initial location `(start, 0)`. The input has been eliminated — the
position rides in the control — and nothing here reads a letter. -/
theorem reaches_both :
    (ofMachine both word).Reaches
      (target both word (Config.FinalState {St.left, St.right}))
      (configAt St.start 0 both.initialStack) :=
  (reaches_iff_acceptsWith popsOne_both).2 acceptsWith_both

/-- …and back: reachability in the compiled system is acceptance in the automaton. -/
example :
    (ofMachine both word).Reaches
        (target both word (Config.FinalState {St.left, St.right}))
        (configAt St.start 0 both.initialStack) ↔
      both.AcceptsWith (Config.FinalState {St.left, St.right}) word :=
  reaches_iff_acceptsWith popsOne_both

/-! ## A rejection, from the empty stack

Every rule of an alternating pushdown system pops a symbol, so an empty-stacked
configuration reaches the target set only if it is already in it. -/

theorem not_reaches_emptyStack :
    ¬ (ofMachine both word).Reaches
        (target both word (Config.FinalState {St.left, St.right}))
        ⟨(St.start, 2), []⟩ := by
  rw [System.reaches_iff_target_of_stack_nil rfl]
  rintro (hacc | hg)
  · simp [Config.FinalState, Config.Read, Set.mem_insert_iff] at hacc
  · simp [split, toLeft] at hg

end Silmaril.Computability.Pds.Examples
