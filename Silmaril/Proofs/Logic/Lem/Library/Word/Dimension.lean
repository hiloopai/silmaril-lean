module
public import Silmaril.Logic.Lem.Library.Word.Defs
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs
private theorem candidate_table :
    widths.all (fun n => widthCandidate ("ty" ++ toString n) == n) = true := by decide +kernel

theorem widthCandidate_eq {n : Nat} (h : n ∈ widths) : widthCandidate ("ty" ++ toString n) = n :=
  beq_iff_eq.mp (List.all_eq_true.mp candidate_table n h)

theorem in_widths (n : Nat) : n ∈ widths ↔ 0 < n ∧ (n ≤ 257 ∨ n ∈ extraWidths) := by
  have pos : 0 ∉ extraWidths := by decide +kernel
  simp [widths, List.mem_range']
  constructor
  · rintro (⟨i,hi,rfl⟩ | he)
    · omega
    · exact ⟨Nat.pos_of_ne_zero (fun e => pos (e ▸ he)), Or.inr he⟩
  · rintro ⟨hn,h | h⟩
    · exact Or.inl ⟨n-1, by omega, by omega⟩
    · exact Or.inr h

theorem lookup_iff (P : Profile) (name : String) (n : Nat) :
    P.lookup name = some n ↔ name = "ty" ++ toString n ∧ n ∈ widths ∧ P.admits n = true := by
  constructor
  · simp [Profile.lookup, Option.bind_eq_some_iff, guard, in_widths]
    grind
  · rintro ⟨rfl, hw, ha⟩
    unfold Profile.lookup
    rw [widthCandidate_eq hw]
    obtain ⟨pos,allowed⟩ := (in_widths n).mp hw
    simp [pos,allowed,ha,guard]
end Silmaril.Logic.Lem.Library.Word.Proofs
