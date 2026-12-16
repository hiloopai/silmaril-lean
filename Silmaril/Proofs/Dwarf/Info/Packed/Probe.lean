module

public import Silmaril.Dwarf.Info.Packed.Defs
import Silmaril.Dwarf.Info.Framing.Thms
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes
import Silmaril.Proofs.Dwarf.Info.Packed.Step

public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed
open Framing (Session State Mark Path Reached Result)
variable {m : Machine} {st next : State} {count goal : Nat} {res : Result}

private theorem single {s : Session} {x : Mark} (ok : s.step st = .ok (x, next))
    (le : st.pos ≤ goal) :
    s.chunk st 1 goal = .ok ([x], next) ∧ x.extent.start = st.pos ∧ st.pos < next.pos := by
  have check := ok
  unfold Session.step at check
  split at check
  · contradiction
  · split at check
    · rename_i valid
      cases check
      obtain ⟨lo, lt, _, bound⟩ := valid
      have ne : st.pos ≠ s.data.size := by omega
      refine ⟨?_, lo, lt⟩
      simp [Session.chunk, Session.chunk.go, Session.finished, ne, Nat.not_lt.mpr le, ok]
    · contradiction

theorem probe (ready : Reached m.session st) (ok : m.probe st count goal = some (res, next)) :
    Reached m.session next ∧ Justified m.session goal res ∧
      ∃ ms, Path m.session st ms next ∧ ms.length ≤ count ∧
        (res = .pending → ms.length = count ∧ next.pos ≤ goal) := by
  have zero {st : State} (h : Reached m.session st) (le : st.pos ≤ goal)
      (endOfSection : st.pos = m.info.size ∧ st.active.isNone) :
      Framing.Answered m.session goal none := by
    have size : m.session.data.size = m.info.size := (image _).1
    have done : m.session.finished st := by simp [Session.finished, size, endOfSection]
    exact Framing.chunk_answer h (n := 0) (xs := []) (last := st) rfl le (.inr done)
  induction count generalizing st with
  | zero =>
    rw [Machine.probe] at ok
    split at ok
    · contradiction
    · split at ok
      · cases ok
        exact ⟨ready, zero ready (by omega) (by assumption), [], .nil _, by simp⟩
      · cases ok
        exact ⟨ready, trivial, [], .nil _, by simp; omega⟩
  | succ n ih =>
    rw [Machine.probe] at ok
    split at ok
    · contradiction
    · split at ok
      · cases ok
        exact ⟨ready, zero ready (by omega) (by assumption), [], .nil _, by simp⟩
      · obtain ⟨⟨x, mid⟩, run, tail⟩ := Option.bind_eq_some_iff.mp ok
        have le : st.pos ≤ goal := by omega
        have go := step run
        obtain ⟨one, pos, _⟩ := single go le
        have reached : Reached m.session mid := .next ready one
        dsimp only at tail
        split at tail
        · rename_i lt
          cases tail
          refine ⟨reached, ?_, [x], .cons go (.nil _), by simp⟩
          have ans := Framing.chunk_answer ready one le (.inl lt)
          by_cases eq : goal = st.pos
          · simpa [Justified, Framing.atStart, pos, eq] using ans
          · simpa [Justified, Framing.atStart, pos, eq, Ne.symm eq] using ans
        · obtain ⟨last, answer, ms, path, len, pending⟩ := ih reached tail
          refine ⟨last, answer, x :: ms, .cons go path, by simpa, fun p => ?_⟩
          simpa using pending p

end Silmaril.Proofs.Dwarf.Info.Packed
