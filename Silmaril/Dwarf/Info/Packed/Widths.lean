module

public import Silmaril.Dwarf.Info.Packed.Payload

/-! # Certificates for a run of fixed-width leaf DIEs -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Packed

/-- The size must be independent of the actual payload bytes. -/
def fixed (h : Header) (s : Spec) : Option Nat :=
  if s.form = 0x16 ∨ s.implicitValue.isSome ≠ (s.form == 0x21) ∨
      (formClasses h.version s.form).isEmpty then none
  else match layout h s.form s.implicitValue with
    | some (.fixed n) => some n
    | some (.address n) => if n ∈ [1, 2, 4, 8] then some n else none
    | some (.empty _) => some 0
    | _ => none

def widths (h : Header) : List Spec → Option Nat
  | [] => some 0
  | s :: ss => (fixed h s).bind fun n => (widths h ss).map (n + ·)

/-- Single-byte abbreviation code, non-root leaf tag and a fixed
payload width. The enclosing child list stays open throughout the run. -/
def leafWidth (a : Framing.Active) (code : Nat) : Option Nat := do
  let d ← a.table.declarations.find? (·.code == code)
  if a.depth ≠ 0 ∧ code ≠ 0 ∧ code < 128 ∧ d.children = false ∧
      d.tag ∉ [0x11, 0x3c, 0x41, 0x4a] ∧ knownTag a.header.version d.tag then
    widths a.header d.specs
  else none

/-- No hypothesis on the payloads. All code positions must match,
including the first and last. -/
def Codes (v : View) (pos stride count code : Nat) : Prop :=
  ∀ k, k < count → (v.byte (pos + k * stride)).toNat = code

/-- Optional finite check when no algebraic description of the code
bytes is available. Bounds and declaration checks belong to `jump`. -/
def checkCodes (v : View) (pos stride count code : Nat) : Bool :=
  (List.range count).all fun k => (v.byte (pos + k * stride)).toNat == code

end Silmaril.Dwarf.Info.Packed
