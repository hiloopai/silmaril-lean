module

public import Silmaril.Computability.Pds.Bridge.Thms

/-!
# The decision bridge, run

Two pop-one alternating pushdown automata over a one-symbol stack alphabet, decided on
supplied words by computation.

* `both` branches universally at `start` into two branches that each read the word and then
  drain the stack. Its decisions are checked in all three acceptance modes, accepting and
  rejecting.
* `vacuous` has an **empty universal group** at a state it can step into. That group accepts
  outright, whatever is left of the input and whatever is on the stack, so the machine
  accepts every word — and the decision procedure says so, through the `vacuousRoots` part
  of the compiled target automaton.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Bridge.Examples

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Bridge

/-- The input alphabet: `a` is read, `b` is read by nothing. -/
inductive Letter where
  /-- The letter the branches read. -/
  | a
  /-- A letter no transition reads. -/
  | b
  deriving DecidableEq, Repr

/-- The one stack symbol. -/
inductive Sym where
  /-- The only stack symbol. -/
  | X
  deriving DecidableEq, Repr

/-- The stack alphabet is covered by this list, which the bridge requires. -/
def letters : List Sym := [.X]

theorem hletters : ∀ γ : Sym, γ ∈ letters := by
  intro γ
  cases γ
  simp [letters]

/-! ## A machine with a universal branch -/

/-- Control states of `both`. -/
inductive St where
  /-- Where the universal group is taken. -/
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

/-- The left branch may drain the stack. -/
def drainLeft : Transition St Letter Sym :=
  { source := .left, read := none, pop := [.X], target := .left, push := [] }

/-- The right branch may drain the stack. -/
def drainRight : Transition St Letter Sym :=
  { source := .right, read := none, pop := [.X], target := .right, push := [] }

/-- The universal branching group at `start`. -/
def split : Alternating.Universal St Letter Sym := ⟨.start, [toLeft, toRight]⟩

/-- Branch universally, then read `a`s down each branch, then optionally drain. -/
@[reducible] def both : Alternating.Machine St Letter Sym :=
  { start := .start
    initialStack := [.X]
    existential := [readLeft, readRight, drainLeft, drainRight]
    universal := [split] }

theorem popsOne_both : PopsOne both := by
  intro t ht
  simp only [Alternating.Machine.transitions, split, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨Sym.X, rfl⟩

/-! ### Decided, in all three modes

Each check is a computation: `Stable` says a further saturation round adds nothing, which
`decide` discharges, and then the bridge theorem turns the Boolean into an `iff` with
`Alternating.Machine.AcceptsWith`. -/

/-- `a` is accepted by empty stack: both branches read it and drain. -/
theorem accepts_a_emptyStack :
    both.AcceptsWith Config.EmptyStack [Letter.a] :=
  (acceptsWith_iff_decideEmptyStack (n := 6) popsOne_both hletters (by decide)).1 (by decide)

/-- `b` is not: nothing reads it, so no branch can finish the word. -/
theorem not_accepts_b_emptyStack :
    ¬ both.AcceptsWith Config.EmptyStack [Letter.b] := by
  intro h
  have := (acceptsWith_iff_decideEmptyStack (n := 6) popsOne_both hletters (by decide)).2 h
  revert this
  decide

/-- `a` is accepted by final state, in the two branch states. -/
theorem accepts_a_finalState :
    both.AcceptsWith (Config.FinalState {q | q ∈ [St.left, St.right]}) [Letter.a] :=
  (acceptsWith_iff_decideFinalState (n := 6) (F := [St.left, St.right]) popsOne_both
    hletters (by decide)).1 (by decide)

/-- `a` is not accepted by final state `start`: the branches never return there. -/
theorem not_accepts_a_finalState_start :
    ¬ both.AcceptsWith (Config.FinalState {q | q ∈ [St.start]}) [Letter.a] := by
  intro h
  have := (acceptsWith_iff_decideFinalState (n := 6) (F := [St.start]) popsOne_both
    hletters (by decide)).2 h
  revert this
  decide

/-- `a` is accepted by final state and empty stack together. -/
theorem accepts_a_finalStateEmptyStack :
    both.AcceptsWith (Config.FinalStateEmptyStack {q | q ∈ [St.left, St.right]})
      [Letter.a] :=
  (acceptsWith_iff_decideFinalStateEmptyStack (n := 6) (F := [St.left, St.right])
    popsOne_both hletters (by decide)).1 (by decide)

/-! ## A machine with an empty universal group -/

/-- Control states of `vacuous`. -/
inductive Vst where
  /-- Where the machine starts. -/
  | start
  /-- Where the empty universal group sits. -/
  | vac
  deriving DecidableEq, Repr

/-- The ε-move into the vacuous state. -/
def toVac : Transition Vst Letter Sym :=
  { source := .start, read := none, pop := [.X], target := .vac, push := [.X] }

/-- A machine that can step into a state carrying an empty universal group. -/
@[reducible] def vacuous : Alternating.Machine Vst Letter Sym :=
  { start := .start
    initialStack := [.X]
    existential := [toVac]
    universal := [⟨.vac, []⟩] }

theorem popsOne_vacuous : PopsOne vacuous := by
  intro t ht
  simp only [Alternating.Machine.transitions, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact ⟨Sym.X, rfl⟩

/-- **The empty universal group accepts outright.** `b` is read by nothing and the stack is
never emptied, yet the machine accepts `b` by empty stack — because the empty group is the
one vacuous acceptance in the model, and it constrains neither the remaining input nor the
stack. The decision procedure agrees, through the `vacuousRoots` part of the compiled
target automaton. -/
theorem vacuous_accepts_b :
    vacuous.AcceptsWith Config.EmptyStack [Letter.b] :=
  (acceptsWith_iff_decideEmptyStack (n := 4) popsOne_vacuous hletters (by decide)).1
    (by decide)

/-- The same word under final-state acceptance at a state the machine never finishes in. -/
theorem vacuous_accepts_b_finalState :
    vacuous.AcceptsWith (Config.FinalState {q | q ∈ ([] : List Vst)}) [Letter.b] :=
  (acceptsWith_iff_decideFinalState (n := 4) (F := ([] : List Vst)) popsOne_vacuous
    hletters (by decide)).1 (by decide)

/-! ## The same decisions, on the optimized path

Every machine above, decided again through [the fast solver](../Solver/Defs.lean): the
optimized round of the obligation-set dynamic program, iterated with an **early stop**, and
acceptance evaluated as one Boolean per state per stack suffix. `StableFast` says the loop
stopped early — it is the loop's own test — and `decide` discharges it, so these are the
decisions as actually run, not a different statement about them.

Nothing on this path evaluates `Saturation.leadSets`, `List.sections` or
`Saturation.acceptsCheck`. -/

/-- `a` is accepted by empty stack — decided by the early-stop loop. -/
theorem accepts_a_emptyStack_fast :
    both.AcceptsWith Config.EmptyStack [Letter.a] :=
  (acceptsWith_iff_decideEmptyStackFast (fuel := 6) popsOne_both hletters
    (by decide)).1 (by decide)

/-- `b` is not, on the same path. -/
theorem not_accepts_b_emptyStack_fast :
    ¬ both.AcceptsWith Config.EmptyStack [Letter.b] := by
  intro h
  have := (acceptsWith_iff_decideEmptyStackFast (fuel := 6) popsOne_both hletters
    (by decide)).2 h
  revert this
  decide

/-- `a` is accepted by final state, in the two branch states. -/
theorem accepts_a_finalState_fast :
    both.AcceptsWith (Config.FinalState {q | q ∈ [St.left, St.right]}) [Letter.a] :=
  (acceptsWith_iff_decideFinalStateFast (fuel := 6) (F := [St.left, St.right]) popsOne_both
    hletters (by decide)).1 (by decide)

/-- `a` is not accepted by final state `start`. -/
theorem not_accepts_a_finalState_start_fast :
    ¬ both.AcceptsWith (Config.FinalState {q | q ∈ [St.start]}) [Letter.a] := by
  intro h
  have := (acceptsWith_iff_decideFinalStateFast (fuel := 6) (F := [St.start]) popsOne_both
    hletters (by decide)).2 h
  revert this
  decide

/-- `a` is accepted by final state and empty stack together. -/
theorem accepts_a_finalStateEmptyStack_fast :
    both.AcceptsWith (Config.FinalStateEmptyStack {q | q ∈ [St.left, St.right]})
      [Letter.a] :=
  (acceptsWith_iff_decideFinalStateEmptyStackFast (fuel := 6) (F := [St.left, St.right])
    popsOne_both hletters (by decide)).1 (by decide)

/-- **The vacuous universal group, on the optimized path.** `b` is read by nothing and the
stack is never emptied, and the machine still accepts `b` by empty stack through the empty
universal group. The optimized decision agrees. -/
theorem vacuous_accepts_b_fast :
    vacuous.AcceptsWith Config.EmptyStack [Letter.b] :=
  (acceptsWith_iff_decideEmptyStackFast (fuel := 4) popsOne_vacuous hletters (by decide)).1
    (by decide)

theorem vacuous_accepts_b_finalState_fast :
    vacuous.AcceptsWith (Config.FinalState {q | q ∈ ([] : List Vst)}) [Letter.b] :=
  (acceptsWith_iff_decideFinalStateFast (fuel := 4) (F := ([] : List Vst)) popsOne_vacuous
    hletters (by decide)).1 (by decide)

/-! ## The two solvers compute the same Booleans

Checked, not just proved: the optimized decision and the specification decision agree on
each of these inputs, accepting and rejecting. -/

example : decideEmptyStackFast both [Letter.a] letters 6
    = decideEmptyStack both [Letter.a] letters 6 := by decide

example : decideEmptyStackFast both [Letter.b] letters 6
    = decideEmptyStack both [Letter.b] letters 6 := by decide

example : decideFinalStateFast both [Letter.a] letters [St.start] 6
    = decideFinalState both [Letter.a] letters [St.start] 6 := by decide

example : decideEmptyStackFast vacuous [Letter.b] letters 4
    = decideEmptyStack vacuous [Letter.b] letters 4 := by decide

/-! ## The early stop really stops

The loop returns the same automaton at every fuel past the one it stopped at, and its
stability test holds at a fuel far below the proved sufficient `fastFuel`. -/

example : StableFast both [Letter.a] (targetEmptyStack both [Letter.a] letters) 3 := by
  decide

example : (solveFast both [Letter.a] (targetEmptyStack both [Letter.a] letters) 6).edges
    = (solveFast both [Letter.a] (targetEmptyStack both [Letter.a] letters) 4).edges := by
  decide

end Silmaril.Computability.Pds.Bridge.Examples
