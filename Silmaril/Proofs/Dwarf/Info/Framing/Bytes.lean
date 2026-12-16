module

public import Silmaril.Dwarf.Info.Framing.Defs
import Silmaril.Dwarf.Info.Payload.Thms
import Silmaril.Proofs.Dwarf.Info.Framing.Path

public section
namespace Silmaril.Proofs.Dwarf.Info.Framing

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing
variable {s : Session} {st mid last : State} {m : Mark} {ms : List Mark}

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

private theorem read_ok (h : s.step st = .ok (m, mid)) : s.read st = .ok (m, mid) := by
  unfold Session.step at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

theorem frames (path : Path s st ms last) : Frames s st ms last := by
  induction path with
  | nil => exact .nil _
  | @cons st m mid ms last run _ ih =>
    have step := read_ok run
    obtain ⟨pos, a⟩ := st
    cases a with
    | none =>
      simp only [Session.read] at step
      obtain ⟨_, _, step⟩ := bind_ok step
      obtain ⟨⟨⟨fmt, body⟩, _⟩, _, step⟩ := bind_ok step
      obtain ⟨⟨raw, first⟩, hdr, step⟩ := bind_ok step
      dsimp only at step
      split at step
      · rename_i valid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
        split at step
        · rename_i hit
          cases step
          have eq := List.find?_some hit
          exact .header (Payload.header_id hdr) valid.1.1 valid.2
            (List.mem_of_find?_eq_some hit) (eq_of_beq eq) ih
        · contradiction
      · contradiction
    | some a =>
      simp only [Session.read] at step
      obtain ⟨c, cur, step⟩ := bind_ok step
      obtain ⟨⟨ev, rest⟩, read, trans⟩ := bind_ok step
      unfold Session.cursor at cur
      split at cur
      · cases cur
        exact .event rfl rfl rfl (Payload.event_sound read) trans ih
      · contradiction

end Silmaril.Proofs.Dwarf.Info.Framing
