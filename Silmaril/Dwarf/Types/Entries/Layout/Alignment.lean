module

public import Silmaril.Dwarf.Types.Entries.Defs

/-! # DWARF 5 §2.24 and independent subobject alignment requirements -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Entries.Layout

/-- Byte alignment. Inference makes a proposal only when the DIE omits the attribute. -/
inductive Alignment where
  | declared (bytes : Nat)
  | inferred (bytes : Nat)
  deriving Repr, DecidableEq

def Alignment.bytes : Alignment → Nat
  | .declared n | .inferred n => n

/-- Evidence at the original DIE. Zero, an unreadable attribute and a v4 extension
cannot count as absence. The number is a divisor of the address, never an exponent. -/
def Alignment.Reports (d : Info.Target) (fallback : Nat) : Alignment → Prop
  | .inferred n => d.die.attribute 0x88 = none ∧ n = fallback ∧ 0 < n
  | .declared n => d.owner.header.version = .v5 ∧ 0 < n ∧
    ∃ a ∈ (d.die.attribute 0x88).toList,
      Info.attributeClass .standard .v5 0x88 a.form = some .constant ∧
      (a.value = .unsigned n ∨ a.value = .signed (.ofNat n))

instance (d fallback a) : Decidable (Alignment.Reports d fallback a) := by
  cases a <;> unfold Alignment.Reports <;> infer_instance

def alignment? (d : Info.Target) (fallback : Nat) : Option Alignment := do
  let value ← constant? d 0x88
  match value with
  | none => if fallback > 0 then some (.inferred fallback) else none
  | some n => if version d = 5 ∧ n > 0 then some (.declared n) else none

/-- A non-packed, byte-addressable subobject. Its effective requirement may be
stronger than that of its type. Both must hold at every aligned parent address. -/
def Compatible (parent offset required natural : Nat) : Prop :=
  0 < required ∧ 0 < natural ∧ required ∣ parent ∧ required ∣ offset ∧ natural ∣ required
  deriving Decidable

end Silmaril.Dwarf.Types.Entries.Layout
