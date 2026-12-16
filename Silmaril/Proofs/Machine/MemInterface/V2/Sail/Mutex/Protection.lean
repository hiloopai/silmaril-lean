module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.Ownership
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T : Type} [DecidableEq T] {w w' : Owners T} {es : List (WordEvent T)}

private theorem occurrence {k x : Nat} {e f : XEvent T} {xs ys : List (RaceUB.Action T)}
    (run : Execution OwnerStep w es w') (guard : Protected k x (w k) es)
    (whereAt : es.map (Sum.elim RaceUB.Action.mem action) = xs ++ .mem e :: ys)
    (covers : RaceUB.Covers e x) (held : w' k = some f.thread) : RaceUB.HB e ys f := by
  induction run generalizing xs with
  | nil => simp at whereAt
  | @cons w u w' a es step rest ih =>
    cases xs with
    | nil =>
      cases a with
      | inr => simp [action] at whereAt
      | inl b =>
        obtain ⟨head, rfl⟩ := List.cons.inj whereAt
        have eq : b = e := RaceUB.Action.mem.inj head
        subst b
        exact protected_hb rest ((congrFun step k).symm.trans (guard.1 covers)) held
    | cons _ xs =>
      have tail := (List.cons.inj whereAt).2
      cases a with
      | inl =>
        rw [show w = u from step] at guard
        exact ih guard.2 tail held
      | inr a =>
        change Protected k x (ownerAfter k _ (.inr a)) _ at guard
        rw [← owner_after step] at guard
        exact ih guard tail held

theorem protected_no_race (p : RaceUB.Policy) (f : XEvent T)
    (run : Execution OwnerStep w es w')
    (guard : ∀ x, RaceUB.Covers f x → ∃ k, Protected k x (w k) es ∧ w' k = some f.thread) :
    RaceUB.detects p ((es.map (Sum.elim RaceUB.Action.mem action)).foldl RaceUB.record [])
      (.mem f) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro race
  obtain ⟨pre, e, between, pos, conflict, unordered⟩ := (RaceUB.detects_iff ..).mp race
  obtain ⟨_, x, left, right⟩ := (RaceUB.conflicts_iff ..).mp conflict
  obtain ⟨k, protectedPrefix, held⟩ := guard x right
  exact unordered (occurrence run protectedPrefix pos left held)

end Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs
