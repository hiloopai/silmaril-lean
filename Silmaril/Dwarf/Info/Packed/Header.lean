module

public import Silmaril.Dwarf.Info.Packed.Bytes

/-! # Reconstruct and check an original DWARF 4/5 header image -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Packed

/-- The raw v4 unit kind precedes root-tag inference. -/
def rawKind (h : Header) : Bool :=
  h.version == .v5 || h.kind.number == (if h.id.space == .types then 2 else 1)

/-- Propose a header from indexed bytes. Only the checked image in
`View.header` authorizes a step. Out-of-range guesses cannot authorize it. -/
def View.candidate (v : View) (id : UnitId) : Header :=
  let i := id.start
  let word := v.uint i 4
  let wide := word == 0xffffffff
  let fmt := if wide then Wire.Format.dwarf64 else .dwarf32
  let w := fmt.offsetSize
  let body := i + fmt.lengthSize
  let stop := body + (if wide then v.uint (i + 4) 8 else word)
  let old := v.uint body 2 == 4
  let code := if old then (if id.space == .types then 2 else 1) else v.uint (body + 2) 1
  let size := v.uint (if old then body + 2 + w else body + 3) 1
  let off := v.uint (if old then body + 2 else body + 4) w
  let extra := body + (if old then 3 else 4) + w
  let kind := match code with
    | 2 => Kind.typeUnit (v.uint extra 8) (v.uint (extra + 8) w)
    | 3 => .partialUnit
    | 4 => .skeleton (v.uint extra 8)
    | 5 => .splitCompile (v.uint extra 8)
    | 6 => .splitType (v.uint extra 8) (v.uint (extra + 8) w)
    | _ => .compile
  ⟨id, if old then .v4 else .v5, fmt, size, off, kind, stop⟩

def View.header (v : View) (id : UnitId) : Option Header :=
  let h := v.candidate id
  if h.allowed && rawKind h && h.representable && h.first < h.stop && h.stop ≤ v.size &&
      v.digits id.start (h.first - id.start) == h.image .little then some h else none

end Silmaril.Dwarf.Info.Packed
