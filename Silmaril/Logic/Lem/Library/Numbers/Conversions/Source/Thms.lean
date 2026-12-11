module

public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Conversions.Source

/-! # Signed overflow and agreement for the linked Num conversions -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Conversions.Source

/-- All six exported functions resolve and have the indicated modular values. -/
theorem equations (p : Profile) (e : Op D) (he : e ∈ conversions) :
    read p e = some e.value :=
  Proofs.equations p e he

theorem agrees (p q : Profile) (e : Op D) (he : e ∈ conversions) :
    read p e = read q e := by
  rw [equations p e he, equations q e he]

/-- In the same linked world, each equation is available to
`Op.Realized.map`, `Op.hol4_iff` and `Op.isabelle_iff`. -/
theorem realized (p : Profile) :
    ∃ d, linked p = .ok d ∧ ∀ e ∈ conversions, e.Realized d.world.frame :=
  Proofs.realized p

theorem roundTrip32 (p q : Profile) (x : BitVec 32) :
    ((read p widen).bind fun f => (read q narrow).map fun g => g (f x)) = some x := by
  rw [equations p widen (by simp [conversions]), equations q narrow (by simp [conversions])]
  exact congrArg some (narrow_wide (v := 64) (by decide) x)

/-- Recover the input after two independently selected casts exactly
when the signed 64-bit value fits in the signed 32-bit range. -/
theorem roundTrip_iff (p q : Profile) (x : BitVec 64) :
    ((read p narrow).bind fun f => (read q widen).map fun g => g (f x)) = some x ↔
      -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
  rw [equations p narrow (by simp [conversions]), equations q widen (by simp [conversions])]
  exact (Option.some.injEq _ _).to_iff.trans (wide_narrow_iff (w := 32) (by decide) (by decide) x)

example (q r : Int → Int) :
    (read (.hol q r) narrow).map (fun f => (f 2147483648#64).toInt) = some (-2147483648) := by
  rw [equations _ _ (by simp [conversions])]
  decide +kernel

end Silmaril.Logic.Lem.Library.Numbers.Conversions.Source
