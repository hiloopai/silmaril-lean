module

public import Silmaril.Logic.Lem.Targets.Defs

public section

namespace Silmaril.Logic.Lem.Targets.Proofs

universe u v

theorem reflects_at (T : Family.{u, v}) {F : Core.Fragment} {n : Nat} {l : T.Layout n}
    {b : T.Bind F l} (cover : T.CoversTheories b) (Γ : Set (T.room l).Sen) (s : (T.room l).Sen)
    (h : (T.plain.room F).Entails (T.atBinding b '' Γ) (T.atBinding b s)) :
    (T.room l).Entails Γ s := by
  intro N hN
  obtain ⟨M, eq⟩ := cover N
  have same (p : (T.room l).Sen) : T.holds M (T.atBinding b p) ↔ (T.room l).Sat N p := by
    have hp := Set.ext_iff.mp eq p
    simpa [Institution.Room.theoryOf, Family.holds, Family.atBinding] using hp
  apply (same s).mp
  apply h M
  rintro _ ⟨p, hp, rfl⟩
  exact (same p).mpr (hN p hp)

end Silmaril.Logic.Lem.Targets.Proofs
