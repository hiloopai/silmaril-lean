module

public import Silmaril.Logic.Lem.Numeric.Shallow.Thms
public import Silmaril.Logic.Lem.Development.Definitions.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Proofs
open Core (TypeModel Model Fragment Hom)
variable {n k : Nat} {T : TypeModel} {F : Fragment}

theorem equations (s : Scheme n k) (f : Hom s.fragment F) (ds : Core.Definitions F s.fragment) (M : @Model T F) :
    letI := T
    (∀ ν ok δ ρ, (Indreln.Binders.global (f _ (.mk ν ok))).eval M δ ρ =
      (ds _ (.mk ν ok)).eval M δ ρ) ↔
    s.valuesEquiv T (M.reduct f) = s.valuesEquiv T (ds.model M) := by
  let _ := T
  have one (ν : Assignment k) (ok : Satisfies s.ranges ν) :
      (∀ δ ρ, (Indreln.Binders.global (f _ (.mk ν ok))).eval M δ ρ =
        (ds _ (.mk ν ok)).eval M δ ρ) ↔
      ∀ δ, (M.reduct f) _ (.mk ν ok) δ = ds.model M _ (.mk ν ok) δ :=
    (Lem.ToHOL.equation_holds_iff ⟨T, M⟩ _ _).symm.trans
      (Development.body_equation_iff ⟨T, M⟩ _ _)
  rw [(s.valuesEquiv T).injective.eq_iff]
  constructor
  · intro h
    funext t c δ
    cases c with
    | mk ν ok => exact (one ν ok).mp (h ν ok) δ
  · intro h ν ok
    exact (one ν ok).mpr fun δ => by rw [h]

end Silmaril.Logic.Lem.Numeric.Proofs
