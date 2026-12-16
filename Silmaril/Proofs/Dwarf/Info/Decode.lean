module

public import Silmaril.Dwarf.Info.Decode
import Silmaril.Proofs.Dwarf.Info.Tree

public section
namespace Silmaril.Proofs.Dwarf.Info

open Silmaril.Dwarf Silmaril.Dwarf.Info

theorem checkSection_iff (p : Profile) (obj : Nat) (s : Space) (lim pos : Nat)
    (us : List DebugUnit) :
    checkSection p obj s lim pos us ↔ Covers p obj s lim pos us := by
  induction us generalizing pos with
  | nil => simp [checkSection, Covers]
  | cons u us ih =>
    simp only [checkSection, Covers, Bool.and_eq_true, beq_iff_eq, check_iff, ih, and_assoc]

theorem decode_sound {p : Profile} {e : Wire.Endian} {sections : Sections}
    {obj : Nat} {s : Space} {us : List DebugUnit}
    (ok : decode p e sections obj s = .ok us) :
    ∃ bytes, sections s.sectionId = some bytes ∧ Covers p obj s bytes.size 0 us ∧
      ∀ u ∈ us, u.header.Encoded e bytes := by
  unfold decode at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · cases ok
        rename_i valid
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
        exact ⟨_, by assumption, (checkSection_iff ..).mp valid.1, valid.2⟩
      · contradiction

end Silmaril.Proofs.Dwarf.Info
