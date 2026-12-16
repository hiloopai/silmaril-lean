module

public import Silmaril.Dwarf.Info.Packed.Defs
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes
import Silmaril.Proofs.Dwarf.Info.Packed.Start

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

end Silmaril.Dwarf.Info.Packed
