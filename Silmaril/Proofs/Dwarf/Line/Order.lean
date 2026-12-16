module

public import Silmaril.Dwarf.Line.Ranges
import Silmaril.Proofs.Dwarf.Line.Matrix

public section

namespace Silmaril.Proofs.Dwarf.Line
open Silmaril.Dwarf.Line

/-- Only a row constrains its successor. A marker forgets the previous sequence. -/
def Follows (rev : List Entry) (p : PC) : Prop :=
  ∀ r, rev.head? = some (.row r) → ¬ p.before r.regs.pc

def Ordered : List Entry → Prop
  | [] => True
  | e :: rest => Follows rest e.pc ∧ Ordered rest

def Invariant (s : State) : Prop :=
  Follows s.reversed s.regs.pc ∧ Ordered s.reversed

theorem move_ok {s t : State} {h : Header} {p : PC}
    (inv : Invariant s) (ok : s.move h p = .ok t) : Invariant t := by
  unfold State.move at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases Except.ok.inj ok
  refine ⟨?_, inv.2⟩
  intro r hr
  have prev := inv.1 r hr
  change ¬ p.before r.regs.pc
  unfold PC.before at *
  omega

theorem addLine_ok {s t : State} {delta : Int}
    (inv : Invariant s) (ok : s.addLine delta = .ok t) : Invariant t := by
  simp only [State.addLine] at ok
  split at ok
  · contradiction
  cases Except.ok.inj ok
  exact inv

theorem emit_ok {s t : State} {h : Header}
    (inv : Invariant s) (ok : s.emit h = .ok t) : Invariant t := by
  unfold State.emit at ok
  split at ok
  · contradiction
  cases Except.ok.inj ok
  refine ⟨?_, inv.1, inv.2⟩
  simp [Follows, Registers.afterCopy, PC.before]

theorem close_ok {s t : State} {h : Header}
    (inv : Invariant s) (ok : s.close h = .ok t) : Invariant t := by
  simp only [State.close] at ok
  split at ok
  · split at ok
    · contradiction
    cases Except.ok.inj ok
    refine ⟨by simp [Follows], ?_, inv.2⟩
    unfold Follows
    grind
  · cases Except.ok.inj ok
    refine ⟨by simp [Follows], ?_, inv.2⟩
    unfold Follows
    grind

theorem step_ok {s t : State} {h : Header} {op : Op}
    (inv : Invariant s) (ok : step h s op = .ok t) : Invariant t := by
  have active : Invariant { s with pending := true } := inv
  cases op <;> simp only [step] at ok
  case copy => exact emit_ok active ok
  case advanceLine => exact addLine_ok active ok
  case endSequence => exact close_ok active ok
  case advancePC | constAddPC | setAddress => exact move_ok active ok
  case fixedAdvancePC =>
    split at ok
    · contradiction
    · exact move_ok active ok
  case defineFile =>
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases Except.ok.inj ok
    exact inv
  case special =>
    split at ok
    · contradiction
    obtain ⟨_, moved, tail⟩ := (ok_bind _ _ _).mp ok
    obtain ⟨_, changed, emitted⟩ := (ok_bind _ _ _).mp tail
    exact emit_ok (addLine_ok (move_ok active moved) changed) emitted
  all_goals cases Except.ok.inj ok; exact inv

theorem executes_ok {h : Header} {a b : State} {ops : List Op}
    (ex : Executes h a ops b) (inv : Invariant a) : Invariant b := by
  induction ex with
  | nil => exact inv
  | cons ok _ ih => exact ih (step_ok inv ok)

theorem ordered_suffix (pre tail : List Entry) (ord : Ordered (pre ++ tail)) :
    Ordered tail := by
  induction pre with
  | nil => exact ord
  | cons _ _ ih => exact ih ord.2

theorem produces_ordered {h : Header} {ops : List Op} {m : Matrix} {span : Span}
    (hp : Produces h ops m) (hc : Consecutive m.entries span) :
    ¬ span.limit.before span.row.regs.pc := by
  obtain ⟨_, _, s, hex, _, rfl⟩ := hp
  have initial : Invariant (State.start h) := by simp [Invariant, Follows, Ordered, State.start]
  have ord := (executes_ok hex initial).2
  obtain ⟨pre, next, tail, eq, bound⟩ := hc
  have rev := congrArg List.reverse eq
  simp [State.finish, List.reverse_append, List.append_assoc] at rev
  rw [rev] at ord
  have pair := ordered_suffix tail.reverse _ ord
  rw [← bound]
  exact pair.1 span.row rfl

/-- A finished transition necessarily appended an end marker. -/
theorem closed_step {h : Header} {s t : State} {op : Op}
    (ok : step h s op = .ok t) (closed : t.pending = false) :
    ∃ a, t.reversed.head? = some (.stop a) := by
  cases op <;> simp only [step] at ok
  case endSequence =>
    simp only [State.close] at ok
    split at ok
    · split at ok
      · contradiction
      · cases Except.ok.inj ok
        exact ⟨_, rfl⟩
    · cases Except.ok.inj ok
      exact ⟨_, rfl⟩
  case special =>
    split at ok
    · contradiction
    obtain ⟨_, moved, tail⟩ := (ok_bind _ _ _).mp ok
    obtain ⟨_, changed, emitted⟩ := (ok_bind _ _ _).mp tail
    clear ok tail
    grind [State.move, State.addLine, State.emit]
  case fixedAdvancePC =>
    split at ok
    · contradiction
    · grind [State.move]
  case defineFile =>
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases Except.ok.inj ok
    contradiction
  case copy | advancePC | advanceLine | constAddPC | setAddress =>
    grind [State.move, State.addLine, State.emit]
  all_goals cases Except.ok.inj ok; contradiction

theorem executes_closed {h : Header} {s t : State} {ops : List Op}
    (ex : Executes h s ops t) (closed : t.pending = false) :
    s = t ∨ ∃ a, t.reversed.head? = some (.stop a) := by
  induction ex with
  | nil => exact .inl rfl
  | cons ok _ ih =>
    rcases ih closed with eq | marked
    · cases eq
      exact .inr (closed_step ok closed)
    · exact .inr marked

theorem produces_closed {h : Header} {ops : List Op} {m : Matrix}
    (hp : Produces h ops m) : m.entries = [] ∨ ∃ a, m.entries.getLast? = some (.stop a) := by
  obtain ⟨_, _, s, ex, closed, rfl⟩ := hp
  rcases executes_closed ex closed with eq | marked
  · cases eq
    exact .inl rfl
  · exact .inr (by simpa [State.finish] using marked)

end Silmaril.Proofs.Dwarf.Line
