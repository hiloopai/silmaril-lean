module

public import Silmaril.Servers.Redis.SortedSetArgv.Scores.Defs
import Silmaril.Servers.Redis.ListArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SortedSetArgv.Scores

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.SortedSetArgv.Scores

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun n : Name => word == n.token) h)
  · intro h
    rw [h]
    cases name <;> rfl

private theorem decodeArgs_sound {name : Name} {args : List Bytes} {request : Data.SortedSets.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · cases h
    exact .zscore
  · cases h
    exact .zmscore
  · contradiction

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      cases selected : name? (foldName word) with
      | none => simp [decode, selected]
      | some name =>
        intro h
        exact .command ((name_iff ..).mp selected) (decodeArgs_sound (by simpa [decode, selected] using h))
  · rintro ⟨token, parsed⟩
    cases parsed <;> simp [decode, (name_iff ..).mpr token, decodeArgs]

end Silmaril.Proofs.Servers.Redis.SortedSetArgv.Scores
