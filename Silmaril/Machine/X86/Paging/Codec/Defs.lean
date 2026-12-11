module

public import Silmaril.Machine.X86.Paging.Defs

/-! Interpretation of an already assembled 64-bit IA-32e entry. Bits
ignored by this profile need no canonical software encoding. -/

@[expose] public section

namespace Silmaril.Machine.X86.Paging.Codec

inductive Reserved where
  | xd | upperPS | unsupported1G | padding | physicalWidth
  deriving DecidableEq, Repr

inductive Layout : Nat → Type where
  | next {n} : Layout (n + 1)
  | leaf {n} (size : Size) (atLevel : size.level = n) : Layout n

variable {n : Nat} {p : Profile}

def Layout.size : Layout n → Size
  | .next => .k4
  | .leaf s _ => s

/-- Bit 7 is PAT at the PT, PS at PD/PDPT, reserved at PML4/PML5. -/
def layout (p : Profile) (bit7 : Bool) : (n : Nat) → Except Reserved (Layout n)
  | 0 => .ok (.leaf .k4 rfl)
  | 1 => if bit7 then .ok (.leaf .m2 rfl) else .ok .next
  | 2 => if !bit7 then .ok .next
         else if p.page1G then .ok (.leaf .g1 rfl) else .error .unsupported1G
  | _ + 3 => if bit7 then .error .upperPS else .ok .next

def flags (w : BitVec 64) : Flags :=
  ⟨⟨w.getLsbD 2, w.getLsbD 1, !w.getLsbD 63⟩,
    w.getLsbD 3, w.getLsbD 4, w.getLsbD 5⟩

def attributes (s : Size) (w : BitVec 64) : Attributes :=
  ⟨w.getLsbD (if s = .k4 then 7 else 12), w.getLsbD 6, w.getLsbD 8,
    w.extractLsb' 59 4⟩

/-- Retain only bits 51 through log₂(size), before checking MAXPHYADDR. -/
def base (s : Size) (w : BitVec 64) : Nat :=
  w.toNat % 2 ^ 52 / s.bytes * s.bytes

/-- Huge pages reserve bits 20:13 or 29:13. Bit 12 is PAT there. -/
def padding (s : Size) (w : BitVec 64) : Nat :=
  w.toNat % s.bytes / 8192

def Layout.entry (w : BitVec 64) : (l : Layout n) → Frame p l.size → Entry p n
  | .next, f => .table (flags w) f
  | .leaf s h, f => .page ⟨s, h, f, flags w, attributes s w⟩

/-- Declarative word relation, including all ignored-bit variants. -/
def Encodes (p : Profile) (n : Nat) (w : BitVec 64) (e : Entry p n) : Prop :=
  (w.getLsbD 0 = false ∧ e = .absent) ∨
  (w.getLsbD 0 = true ∧ (w.getLsbD 63 = false ∨ p.nxe = true) ∧
    w.toNat % 2 ^ 52 < 2 ^ p.maxPhyAddr ∧
    ∃ (l : Layout n) (f : Frame p l.size), layout p (w.getLsbD 7) n = .ok l ∧
      padding l.size w = 0 ∧ f.base = base l.size w ∧ e = l.entry w f)

def decode (p : Profile) (n : Nat) (w : BitVec 64) : Except Reserved (Entry p n) :=
  if !w.getLsbD 0 then .ok .absent
  else if w.getLsbD 63 && !p.nxe then .error .xd
  else match layout p (w.getLsbD 7) n with
  | .error reason => .error reason
  | .ok l =>
    if padding l.size w ≠ 0 then .error .padding
    else match Frame.ofBase? p l.size (base l.size w) with
    | none => .error .physicalWidth
    | some f => .ok (l.entry w f)

end Silmaril.Machine.X86.Paging.Codec
