module

public import Silmaril.Dwarf.Info.Packed.Defs
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes
import Silmaril.Proofs.Dwarf.Info.Packed.Start
import Silmaril.Proofs.Dwarf.Info.Packed.Payload

/-! # Packed little-endian framing contracts -/

public section
namespace Silmaril.Dwarf.Info.Packed

theorem agrees_iff (v : View) (data : ByteArray) : v.Agrees data ↔ v.image = data :=
  Proofs.Dwarf.Info.Packed.agrees_iff v data

theorem ofBytes (data : ByteArray) : (View.ofBytes data).image = data :=
  Proofs.Dwarf.Info.Packed.ofBytes data

theorem slice {v : View} {data : ByteArray} (h : v.Agrees data) {pos n : Nat}
    (lim : pos + n ≤ data.size) :
    (data.extract pos (pos + n)).data.toList = v.digits pos n :=
  Proofs.Dwarf.Info.Packed.slice h lim

theorem start_ok {p : Profile} {info abbr : View} {obj : Nat} {sp : Space} {m : Machine}
    (ok : start p info abbr obj sp = .ok m) :
    Framing.start p .little (sections info abbr sp) obj sp = .ok m.session :=
  Proofs.Dwarf.Info.Packed.start_ok ok

/-- Skipped fields have actual payload witnesses, even when the
checker does not read the values of fixed-width fields or block contents. -/
theorem attributes {v : View} {c : Wire.Cursor} {h : Header} {ss : List Spec} {j : Nat}
    (hd : v.Agrees c.data) (hl : h.stop = c.limit) (ok : v.attributes h c.pos ss = some j) :
    ∃ r xs, Payload.Attributes .little h ss c xs r ∧ r.pos = j :=
  Proofs.Dwarf.Info.Packed.attributes hd hl ok

end Silmaril.Dwarf.Info.Packed
