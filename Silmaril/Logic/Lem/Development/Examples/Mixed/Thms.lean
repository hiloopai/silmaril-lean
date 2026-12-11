module

public import Silmaril.Logic.Lem.Development.Examples.Mixed.Defs
public import Silmaril.Logic.Lem.Development.Coverage.Thms
public import Silmaril.Logic.Lem.Development.Elimination.Defs
import Silmaril.Proofs.Logic.Lem.Development.Mixed

/-! # Unique expansion of every import despite the loss of some intermediate models -/

public section

namespace Silmaril.Logic.Lem.Development.Examples.Mixed

open Core Open

/-- For each nominal interpretation the only surviving choice makes
A.input and the definition B.f constantly true. -/
theorem reaches (I : TypeModel) (Q : Set (Interpretation last.frag)) :
    generic base I ∈ canExtend policy path Q ↔ generic last I ∈ Q :=
  Proofs.reaches I Q

theorem bijective : Function.Bijective (inclusion policy path (standard base)).reduct := by
  apply (bijective_iff _ _ _).mpr
  rintro _ ⟨⟨I, rfl⟩, _⟩
  exact ⟨generic last I, (reaches I _).mpr rfl, fun _ h => ((reaches I _).mp h).symm⟩

/-- Over the final contract B.f returns true on every input. -/
theorem valid : (plain.room ⟨last, follow policy path (standard base)⟩).Entails ∅ (conclusion.map Hom.left) := by
  refine (entails_iff_no_countermodel _ _ _ _ _).mpr (Set.disjoint_left.mpr ?_)
  rintro _ ⟨⟨I, rfl⟩, _⟩ bad
  exact ((reaches I _).mp bad).2 (fun _ _ => rfl)

/-- Although valid, the assertion still uses A.input after substituting B.f. -/
theorem cannot_eliminate : eliminate? path (conclusion.map Hom.left) = none := rfl

theorem prefix_admits (I : TypeModel) : rejected I ∈ (follow policy first (standard base)).admitted :=
  Proofs.prefix_admits I

/-- The identity implementation of A.input cannot pass the private installation. -/
theorem not_covers : ¬ Covers policy path (standard base) :=
  Proofs.not_covers

end Silmaril.Logic.Lem.Development.Examples.Mixed
