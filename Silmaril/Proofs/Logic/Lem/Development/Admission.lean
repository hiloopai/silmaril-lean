module

public import Silmaril.Logic.Lem.Development.Defs

/-! # Admission, expansion and borrowing at a defined environment -/

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core Institution

variable {F G : Fragment} {S T : Signature}

theorem admitted_extend (C : Contract F) (f : Core.Hom F G) (A : Contract G) :
    (C.extend f A).admitted = Interpretation.reduct f ⁻¹' C.admitted ∩ A.admitted := by
  ext N
  constructor
  · rintro ⟨⟨h, k⟩, ps⟩
    refine ⟨⟨h, ?_⟩, k, fun p hp => ps p (Or.inr hp)⟩
    exact fun p hp => (Lem.ToHOL.family.plain.sat_map f N p).mp (ps _ (Or.inl ⟨p, hp, rfl⟩))
  · rintro ⟨⟨h, ps⟩, k, qs⟩
    refine ⟨⟨h, k⟩, ?_⟩
    rintro _ (⟨p, hp, rfl⟩ | hq)
    · exact (Lem.ToHOL.family.plain.sat_map f N p).mpr (ps p hp)
    · exact qs _ hq

end Silmaril.Logic.Lem.Development.Proofs
