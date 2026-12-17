module

public import Silmaril.Dwarf.Info.Links
public import Silmaril.Dwarf.Info.Traversal.Defs

/-! # Raw GNU view attributes in DWARF 5 -/

@[expose] public section
namespace Silmaril.Dwarf.Info.GnuViews

/-- Domain of the original exact-form theorems. Concrete clients of
the three original profiles infer this witness automatically. -/
class Original (p : Profile) : Prop where
  narrow : p ≠ .gnuViewsWide

instance : Original .standard := ⟨by decide⟩
instance : Original .gnuFlags := ⟨by decide⟩
instance : Original .gnuViews := ⟨by decide⟩

/-- Opaque GNU data and its companion on the same DIE. No section
contents, location list, line row or resolved DIE is implied. -/
inductive Pair where
  | locations (viewsOffset locationOffset : Nat)
  | inlineEntry (view entryPC : Nat)
  deriving DecidableEq, Repr

def Pair.source : Pair → Attribute
  | .locations off _ => ⟨0x2137, 0x17, .unsigned off⟩
  | .inlineEntry n _ => ⟨0x2138, 0x0b, .unsigned n⟩

def Pair.companion : Pair → Attribute
  | .locations _ loc => ⟨0x02, 0x17, .unsigned loc⟩
  | .inlineEntry _ pc => ⟨0x52, 0x01, .unsigned pc⟩

/-- Narrow GCC producer shapes. The numeric bounds check the
representation width only. -/
def Pair.Fits (h : Header) (d : Die) : Pair → Prop
  | .locations off loc => d.tag ∈ [0x05, 0x34] ∧
      off < 2 ^ (8 * h.format.offsetSize) ∧ loc < 2 ^ (8 * h.format.offsetSize)
  | .inlineEntry n pc => d.tag = 0x1d ∧ n < 256 ∧ pc < 2 ^ (8 * h.addressSize)

instance (h d x) : Decidable (Pair.Fits h d x) := by
  unfold Pair.Fits
  cases x <;> infer_instance

/-- Conservative applicability for ordinary v5 compilation units.
The original attributes and their final forms remain available. -/
def Applies (h : Header) (d : Die) (a : Attribute) (x : Pair) : Prop :=
  h.version = .v5 ∧ h.kind = .compile ∧ h.id.space = .info ∧ h.allowed ∧
    (d.attrs.map Attribute.name).Nodup ∧ a ∈ d.attrs ∧ a = x.source ∧
    d.attribute x.companion.name = some x.companion ∧ x.Fits h d

instance (h d a x) : Decidable (Applies h d a x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def candidate (d : Die) (a : Attribute) : Option Pair := do
  let .unsigned n := a.value | none
  let b ← d.attribute (if a.name = 0x2137 then 0x02 else 0x52)
  let .unsigned m := b.value | none
  return if a.name = 0x2137 then .locations n m else .inlineEntry n m

/-- Extract a checked pair for a present GNU attribute. Failure
gives no evidence. This never follows either value into another section. -/
def project (h : Header) (d : Die) (a : Attribute) : Option Pair :=
  (candidate d a).filter (fun x => decide (Applies h d a x))

def Applicable (us : List DebugUnit) : Prop :=
  ∀ u ∈ us, ∀ d ∈ u.entries, ∀ a ∈ d.attrs,
    a.name = 0x2137 ∨ a.name = 0x2138 → ∃ x, Applies u.header d a x

/-- Can also check the units returned by Legality.decode. -/
def check (us : List DebugUnit) : Bool :=
  us.all fun u => u.entries.all fun d => d.attrs.all fun a =>
    if a.name = 0x2137 ∨ a.name = 0x2138 then (project u.header d a).isSome else true

/-- Strict traversal with a separate applicability check on all DIEs.
The returned index is exactly the one from the raw profile. -/
def decode (e : Wire.Endian) (src : Sections) (obj : Nat) (sp : Space) :
    Except Error Traversal.Index :=
  match Traversal.decode .gnuViews e src obj sp with
  | .error err => .error err
  | .ok idx =>
    if check idx.units then .ok idx else .error (.invalid "GNU view tag or companion")

end Silmaril.Dwarf.Info.GnuViews
