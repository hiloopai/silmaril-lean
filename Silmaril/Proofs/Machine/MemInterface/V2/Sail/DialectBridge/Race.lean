module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso ra)

open RaceUB (Mark Policy Action)

variable (p : Policy)

private def compatible (e f : Cell) : Prop :=
  RaceUB.conflicts p (sail e) (sail f) = true → (sail f).thread = (sail e).thread

private theorem clean_extra (m : Mark Nat) (xs : List (XEvent Nat)) (h : RaceUB.History Nat) :
    RaceUB.clean p (h ++ [m]) (xs.map Action.mem) ↔
    RaceUB.clean p h (xs.map Action.mem) ∧
      ∀ x ∈ xs, RaceUB.conflicts p m.event x → m.seen (.thread x.thread) := by
  induction xs generalizing h with
  | nil => simp [RaceUB.clean]
  | cons x xs ih =>
    simp only [List.map_cons, RaceUB.clean, RaceUB.record, ← List.cons_append, Bool.and_eq_true,
      ih, List.forall_mem_cons]
    simp [RaceUB.detects]
    grind

private theorem clean_cons (e : Cell) (es : List Cell) :
    RaceUB.clean p [] (((e :: es).map sail).map Action.mem) ↔
      RaceUB.clean p [] ((es.map sail).map Action.mem) ∧ ∀ f ∈ es, compatible p e f := by
  change RaceUB.clean p ([] ++ [Mark.start (sail e)]) ((es.map sail).map Action.mem) ↔ _
  rw [clean_extra]
  simp [Mark.start, compatible]

private theorem ordered (e : Cell) (es : List Cell) (t a : Nat) (k : MemoryDialects.Access Byte)
    (eq : ssa e = .cell t a k) :
    MemoryDialects.ordered (policy p) a k.writes [.thread t] (es.map ssa) ↔
      ∀ f ∈ es, compatible p e f := by
  induction es with
  | nil => simp [MemoryDialects.ordered]
  | cons f es ih =>
    cases f <;> simp only [List.map_cons, ssa, MemoryDialects.ordered, MemoryDialects.spread, MemoryDialects.Sync.link,
      List.forall_mem_cons, Bool.and_eq_true, ih]
    all_goals cases e <;> cases eq <;> cases p <;>
      simp [compatible, sail, XEvent.thread, RaceUB.conflicts, RaceUB.Policy.matches, RaceUB.writes,
        RaceUB.span, MemoryDialects.Access.ordinary, MemoryDialects.Access.writes, MemoryDialects.RacePolicy.clash, policy] <;> omega

theorem clean_iff (es : List Cell) :
    RaceUB.clean p [] ((es.map sail).map Action.mem) ↔ MemoryDialects.raceFree (policy p) (es.map ssa) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [clean_cons, ih]
    cases e with
    | load t a v =>
      simp only [List.map_cons, ssa, MemoryDialects.raceFree, Bool.and_eq_true, decide_eq_true_eq,
        MemoryDialects.Access.ordinary, true_implies]
      rw [ordered p (.load t a v) es t a (.read v) rfl, and_comm]
    | store t a v =>
      simp only [List.map_cons, ssa, MemoryDialects.raceFree, Bool.and_eq_true, decide_eq_true_eq,
        MemoryDialects.Access.ordinary, true_implies]
      rw [ordered p (.store t a v) es t a (.write v) rfl, and_comm]
    | fence t =>
      simp [ssa, MemoryDialects.raceFree, compatible, sail, RaceUB.conflicts, RaceUB.span]

private theorem clean_last (xs : List (Action Nat)) (e : Action Nat) (h : RaceUB.History Nat) :
    RaceUB.clean p h (xs ++ [e]) ↔
      RaceUB.clean p h xs ∧ RaceUB.detects p (xs.foldl RaceUB.record h) e = false := by
  induction xs generalizing h with
  | nil => simp [RaceUB.clean]
  | cons x xs ih => simp [RaceUB.clean, ih, and_assoc]

theorem first_iff (pre : List Cell) (e : Cell) :
    MemoryDialects.FirstRace (policy p) (pre.map ssa) (ssa e) ↔
      RaceUB.clean p [] ((pre.map sail).map Action.mem) ∧
        RaceUB.detects p (((pre.map sail).map Action.mem).foldl RaceUB.record []) (.mem (sail e)) := by
  have before := (clean_iff p pre).trans (MemoryDialects.raceFree_iff ..)
  have after := (clean_iff p (pre ++ [e])).trans (MemoryDialects.raceFree_iff ..)
  simp only [List.map_append, List.map_singleton, clean_last] at after
  unfold MemoryDialects.FirstRace
  grind

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs
