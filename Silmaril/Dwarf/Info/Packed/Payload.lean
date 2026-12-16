module

public import Silmaril.Dwarf.Info.Packed.Bytes

/-! # Locate payload ends without retaining values (DWARF 4/5 §7.5) -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Packed

def advance (stop pos n : Nat) : Option Nat :=
  if pos + n ≤ stop then some (pos + n) else none

def View.lengthField (v : View) (stop pos : Nat) : Option Nat → Option (Nat × Nat)
  | none => v.uleb stop pos
  | some w => (advance stop pos w).map (fun i => (v.uint pos w, i))

/-- Only read bytes needed for framing. In particular, the content of
a large block is skipped by checked addition. -/
def View.skip (v : View) (stop pos : Nat) : Layout → Option Nat
  | .fixed n => advance stop pos n
  | .address n => if n ∈ [1, 2, 4, 8] then advance stop pos n else none
  | .unsignedLeb => (v.uleb stop pos).map Prod.snd
  | .signedLeb => v.slebEnd stop pos
  | .string => v.stringEnd (stop - pos) pos
  | .block w => (v.lengthField stop pos w).bind fun (n, i) => advance stop i n
  | .empty _ => some pos

def View.select (v : View) (stop : Nat) (fuel pos form : Nat) : Option (Nat × Nat) :=
  if form = 0x16 then
    match fuel with
    | 0 => none
    | n + 1 => (v.uleb stop pos).bind fun (f, i) => v.select stop n i f
  else some (form, pos)

def View.attribute (v : View) (h : Header) (pos : Nat) (s : Spec) : Option Nat := do
  let (f, i) ← v.select h.stop (h.stop - pos) pos s.form
  if s.implicitValue.isSome ≠ (s.form == 0x21) ∨ (formClasses h.version f).isEmpty then none
  else
    let l ← layout h f s.implicitValue
    v.skip h.stop i l

def View.attributes (v : View) (h : Header) (pos : Nat) : List Spec → Option Nat
  | [] => some pos
  | s :: ss => (v.attribute h pos s).bind fun i => v.attributes h i ss

end Silmaril.Dwarf.Info.Packed
