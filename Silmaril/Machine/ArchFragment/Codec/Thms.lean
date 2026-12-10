module

public import Silmaril.Machine.ArchFragment.Codec.Defs

/-!
# Laws for generic architecture-fragment codecs
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

universe u v w

namespace Registers

variable {Reg : Type u} {Value : Reg → Type v} {S T U : Reg → Bool}

@[simp] theorem restrict_refl (h : RegisterSubset S S) (x : Registers Reg Value S) :
    restrict h x = x := by
  funext r
  rfl

theorem subset_trans (hst : RegisterSubset S T) (htu : RegisterSubset T U) :
    RegisterSubset S U := by
  intro r hs
  exact htu r (hst r hs)

theorem restrict_trans (hst : RegisterSubset S T) (htu : RegisterSubset T U)
    (x : Registers Reg Value U) :
    restrict hst (restrict htu x) = restrict (subset_trans hst htu) x := by
  funext r
  rfl

end Registers

namespace PartialRepr

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

/-- The representation is characterized by its relation. -/
theorem repr_iff [PartialRepr Ty Regs] (x : Ty) (r : Regs) :
    PartialRepr.repr? x = some r ↔ SimplyRepresented.related x r := by
  constructor
  · exact PartialRepr.sound x r
  · exact PartialRepr.complete x r

end PartialRepr

namespace TotalRepr

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

theorem repr_iff [TotalRepr Ty Regs] (x : Ty) (r : Regs) :
    TotalRepr.repr x = r ↔ SimplyRepresented.related x r := by
  constructor
  · exact TotalRepr.sound x r
  · exact TotalRepr.complete x r

end TotalRepr

namespace PartialParse

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

theorem parse_iff [PartialParse Ty Regs] (r : Regs) (x : Ty) :
    PartialParse.parse? r = some x ↔ SimplyRepresented.related x r := by
  constructor
  · exact PartialParse.sound r x
  · exact PartialParse.complete r x

end PartialParse

namespace TotalParse

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

theorem parse_iff [TotalParse Ty Regs] (r : Regs) (x : Ty) :
    TotalParse.parse r = x ↔ SimplyRepresented.related x r := by
  constructor
  · exact TotalParse.sound r x
  · exact TotalParse.complete r x

end TotalParse

namespace Lossless

variable {A : Type u} {B : Type v} (e : Lossless A B)

@[simp] theorem of_to (a : A) : e.of (e.to a) = a := e.left_inv a
@[simp] theorem to_of (b : B) : e.to (e.of b) = b := e.right_inv b

end Lossless

end Silmaril.Machine.ArchFragment
