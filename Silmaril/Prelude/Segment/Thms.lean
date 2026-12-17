module

public import Silmaril.Prelude.Segment.Defs
import Silmaril.Proofs.Prelude.Segment.Basic

@[expose] public section

namespace Silmaril.PossibleString

universe u
variable {α : Type u}

theorem total_point_deterministic (s : Total α) : Deterministic s.point :=
  Proofs.Prelude.Segment.total_point_deterministic s

theorem total_toList_length (s : Total α) (length : Nat) :
    (s.toList length).length = length :=
  Proofs.Prelude.Segment.total_toList_length s length

theorem segment_deterministic (s : Segment α) : Deterministic s.point :=
  Proofs.Prelude.Segment.point_deterministic s

theorem segment_read?_eq_none_iff (s : Segment α) (i : Nat) :
    s.read? i = none ↔ i ∉ s.interval :=
  Proofs.Prelude.Segment.read?_eq_none_iff s i

theorem segment_support_eq_interval (s : Segment α) :
    support s.point = s.interval :=
  Proofs.Prelude.Segment.support_eq_interval s

theorem segment_toList_ofList (start : Nat) (values : List α) :
    (Segment.ofList start values).toList = values :=
  Proofs.Prelude.Segment.toList_ofList start values

theorem restrict_support_subset (p : Point α) (start len : Nat) :
    support (Segment.restrict p start len) ⊆ Set.Ico start (start + len) :=
  Proofs.Prelude.Segment.restrict_subset p start len

theorem restrict_deterministic {p : Point α} (hp : Deterministic p)
    (start len : Nat) : Deterministic (Segment.restrict p start len) :=
  Proofs.Prelude.Segment.restrict_deterministic hp start len


theorem segment_toByteArray_ofByteArray (start : Nat) (bytes : ByteArray) :
    (Segment.ofByteArray start bytes).toByteArray = bytes :=
  Proofs.Prelude.Segment.toByteArray_ofByteArray start bytes


end Silmaril.PossibleString
