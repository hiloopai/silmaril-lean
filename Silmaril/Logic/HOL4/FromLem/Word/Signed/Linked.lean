module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Thms

public section

/-! # Signed casts in the selected linked Num declarations -/

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed

open Lem.Library.Numbers
open Conversions.Source (narrow widen read equations conversions)

theorem narrow_printer : Printers.ordinary .hol narrow.key =
    some (narrow.ty, .body 1 (.typed (Printers.call key.name) Width.w32.ty)) := rfl

theorem widen_printer : Printers.ordinary .hol widen.key =
    some (widen.ty, .body 1 (.typed (Printers.call key.name) Width.w64.ty)) := rfl

variable {O : TypeOps} (H : Families O)
  (m : @HOL.TermModel _ _ (families H).toHOL)
  {S : Signature (ops O)} (decl : S.lookup key = some (scheme O)) (p : Profile)

private theorem observed {X : Type} (x : X) (P : X → Prop) :
    (∃ g, some x = some g ∧ P g) ↔ P x := by simp

theorem narrow_iff :
    (∃ g, read p narrow = some g ∧ Matches H m decl 6 5 g) ↔ Law H 6 5 (native H m decl 6 5) := by
  rw [equations p narrow (by simp [conversions])]
  exact (observed narrow.value (Matches H m decl 6 5)).trans (kernel_iff H m decl 6 5)

theorem widen_iff :
    (∃ g, read p widen = some g ∧ Matches H m decl 5 6 g) ↔ Law H 5 6 (native H m decl 5 6) := by
  rw [equations p widen (by simp [conversions])]
  exact (observed widen.value (Matches H m decl 5 6)).trans (kernel_iff H m decl 5 6)

example : (FreshName.check (sig O) key).isNone := rfl

example (dn : Law H 6 5 (native H m decl 6 5)) (up : Law H 5 6 (native H m decl 5 6)) :
    native H m decl 5 6 (native H m decl 6 5 (bits H 6 0x80000000#64)) ≠ bits H 6 0x80000000#64 :=
  (roundTrip64_iff H m decl dn up _).not.mpr (by decide +kernel)

end Silmaril.Logic.HOL4.FromLem.Word.Signed
