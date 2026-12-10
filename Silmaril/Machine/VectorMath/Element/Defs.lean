module

/-! # Integer element widths shared by the Arm and RVV mathematical profiles -/

@[expose] public section
namespace Silmaril.Machine.VectorMath

inductive Element where
  | e8 | e16 | e32 | e64
  deriving DecidableEq, Repr

def Element.bits : Element → Nat
  | .e8 => 8
  | .e16 => 16
  | .e32 => 32
  | .e64 => 64

end Silmaril.Machine.VectorMath
