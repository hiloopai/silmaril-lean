module

public import Silmaril.Dwarf.Info.GnuViews.Defs

/-! # Optional fixed unsigned entry-view widths on ordinary v5 units -/

@[expose] public section
namespace Silmaril.Dwarf.Info.GnuViews.Wide

/-- Keep the final form even when a smaller width would encode the same value. -/
inductive Pair where
  | locations (viewsOffset locationOffset : Nat)
  | inlineEntry (width : Width) (view entryPC : Nat)
  deriving DecidableEq, Repr

def Pair.lift : GnuViews.Pair → Pair
  | .locations off loc => .locations off loc
  | .inlineEntry view pc => .inlineEntry .data1 view pc

def Pair.source : Pair → Attribute
  | .locations off loc => (GnuViews.Pair.locations off loc).source
  | .inlineEntry w n _ => ⟨0x2138, w.form, .unsigned n⟩

def Pair.companion : Pair → Attribute
  | .locations off loc => (GnuViews.Pair.locations off loc).companion
  | .inlineEntry _ n pc => (GnuViews.Pair.inlineEntry n pc).companion

/-- The location case delegates to the released companion predicate.
The entry width is independent of the CU's offset and address widths. -/
def Applies (h : Header) (d : Die) (a : Attribute) : Pair → Prop
  | .locations off loc => GnuViews.Applies h d a (.locations off loc)
  | .inlineEntry w n pc =>
    h.version = .v5 ∧ h.kind = .compile ∧ h.id.space = .info ∧ h.allowed ∧
      (d.attrs.map Attribute.name).Nodup ∧ a ∈ d.attrs ∧ a = ⟨0x2138, w.form, .unsigned n⟩ ∧
      d.attribute 0x52 = some ⟨0x52, 0x01, .unsigned pc⟩ ∧
      d.tag = 0x1d ∧ n < 2 ^ (8 * w.bytes) ∧ pc < 2 ^ (8 * h.addressSize)

instance (h d a x) : Decidable (Applies h d a x) := by
  unfold Applies
  cases x <;> infer_instance

def candidate (d : Die) (a : Attribute) : Option Pair := do
  match ← GnuViews.candidate d a with
  | .locations off loc => return .locations off loc
  | .inlineEntry n pc => return .inlineEntry (← Width.ofForm a.form) n pc

/-- Check the attribute, its exact companion and representable widths.
This supplies no evidence about the contents of another section. -/
def project (h : Header) (d : Die) (a : Attribute) : Option Pair :=
  (candidate d a).filter (fun x => decide (Applies h d a x))

def Applicable (us : List DebugUnit) : Prop :=
  ∀ u ∈ us, ∀ d ∈ u.entries, ∀ a ∈ d.attrs,
    a.name = 0x2137 ∨ a.name = 0x2138 → ∃ x, Applies u.header d a x

def check (us : List DebugUnit) : Bool :=
  us.all fun u => u.entries.all fun d => d.attrs.all fun a =>
    if a.name = 0x2137 ∨ a.name = 0x2138 then (project u.header d a).isSome else true

/-- Keep the original section traversal and check all present pairs. -/
def decode (e : Wire.Endian) (src : Sections) (obj : Nat) (sp : Space) :
    Except Error Traversal.Index :=
  match Traversal.decode .gnuViewsWide e src obj sp with
  | .error err => .error err
  | .ok idx =>
    if check idx.units then .ok idx else .error (.invalid "GNU view tag or companion")

end Silmaril.Dwarf.Info.GnuViews.Wide
