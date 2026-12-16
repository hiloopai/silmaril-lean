module

public import Silmaril.Dwarf.Info.Packed.Defs
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes
import Silmaril.Proofs.Dwarf.Info.Packed.Start
import Silmaril.Proofs.Dwarf.Info.Packed.Payload
import Silmaril.Proofs.Dwarf.Info.Packed.Header
import Silmaril.Proofs.Dwarf.Info.Packed.Step
import Silmaril.Proofs.Dwarf.Info.Packed.Probe
import Silmaril.Proofs.Dwarf.Info.Packed.Widths
import Silmaril.Dwarf.Info.Framing.Thms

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

theorem header {v : View} {data : ByteArray} {id : UnitId} {h : Header} (hd : v.Agrees data)
    (ok : v.header id = some h) :
    h.id = id ∧ h.allowed ∧ rawKind h ∧ h.Encoded .little data ∧ h.first < h.stop :=
  Proofs.Dwarf.Info.Packed.checked hd ok

/-- A valid raw header image suffices to replay the released readers.
This result also holds for big-endian images. -/
theorem replay {h : Header} {e : Wire.Endian} {c : Wire.Cursor}
    (a : h.allowed) (raw : rawKind h) (enc : h.Encoded e c.data)
    (pos : c.pos = h.id.start) (lim : c.limit = c.data.size) :
    ∃ body rest r, Read.field (Wire.contribution e) c = .ok ((h.format, body), rest) ∧
      Read.header e h.format h.id body = .ok (h, r) ∧ r.pos = h.first :=
  Proofs.Dwarf.Info.Packed.replay a raw enc pos lim

/-- A successful check implies a released reader step unconditionally. -/
theorem step {m : Machine} {st next : Framing.State} {x : Framing.Mark}
    (ok : m.step st = some (x, next)) : m.session.step st = .ok (x, next) :=
  Proofs.Dwarf.Info.Packed.step ok

/-- Initialize a concrete machine without comparing functions or
reducing the Info image. Check only the abbreviation tables. -/
theorem init {p : Profile} {info abbr : View} {obj : Nat} {sp : Space} {ts : List Traversal.Table}
    (ok : (tables p abbr).toOption = some ts) :
    start p info abbr obj sp = .ok ⟨info, obj, sp, ts⟩ := by
  simp [start, Proofs.Dwarf.Info.Packed.to_ok ok, Except.map]

variable {m : Machine} {st next : Framing.State} {count goal : Nat} {res : Framing.Result}

/-- Restart evidence, query result and the exact underlying path. A
pending segment consumes its full record budget. -/
theorem probe (ready : Framing.Reached m.session st) (ok : m.probe st count goal = some (res, next)) :
    Framing.Reached m.session next ∧ Justified m.session goal res ∧
      ∃ ms, Framing.Path m.session st ms next ∧ ms.length ≤ count ∧
        (res = .pending → ms.length = count ∧ next.pos ≤ goal) :=
  Proofs.Dwarf.Info.Packed.probe ready ok

theorem probe_strict {p : Profile} {info abbr : View} {obj : Nat} {sp : Space}
    {idx : Traversal.Index} {x : Option Framing.Mark}
    (origin : start p info abbr obj sp = .ok m) (ready : Framing.Reached m.session st)
    (ok : m.probe st count goal = some (.answer x, next))
    (strict : Traversal.decode p .little (sections info abbr sp) obj sp = .ok idx) :
    x = (idx.atStart goal).map Framing.project :=
  Framing.answer_strict (start_ok origin) (probe ready ok).2.1 strict

/-- Certify a dense run without reducing a recursive scan. Check a
single declaration, every code byte and the exclusive end. Each payload
may vary freely. The enclosing child list must still be open. -/
theorem jump {a : Framing.Active} {pos code n : Nat}
    (ready : Framing.Reached m.session ⟨pos, some a⟩)
    (ok : leafWidth a code = some n) (codes : Codes m.info pos (1 + n) count code)
    (lt : pos + count * (1 + n) < a.header.stop) (lim : a.header.stop ≤ m.info.size) :
    Framing.Reached m.session ⟨pos + count * (1 + n), some a⟩ :=
  Proofs.Dwarf.Info.Packed.jump ready ok codes lt lim

theorem check_join {v : View} {data : ByteArray} {i n k : Nat}
    (a : v.check data i n) (b : v.check data (i + n) k) : v.check data i (n + k) :=
  Proofs.Dwarf.Info.Packed.check_join a b

theorem checked_image {v : View} {data : ByteArray} (size : data.size = v.size)
    (ok : v.check data 0 v.size) : v.Agrees data :=
  Proofs.Dwarf.Info.Packed.checked_image size ok

/-- Bind a certificate to independently supplied original sections.
Unrelated sections need neither be copied nor compared. -/
theorem start_on {p : Profile} {info abbr : View} {obj : Nat} {sp : Space}
    {sec : Sections} {a b : ByteArray} (ha : sec .abbrev = some a) (hb : sec sp.sectionId = some b)
    (aa : abbr.Agrees a) (bb : info.Agrees b) (ok : start p info abbr obj sp = .ok m) :
    Framing.start p .little sec obj sp = .ok m.session :=
  Proofs.Dwarf.Info.Packed.start_on ha hb aa bb ok

theorem checkCodes_iff {v : View} {pos stride count code : Nat} :
    checkCodes v pos stride count code ↔ Codes v pos stride count code := by
  simp [checkCodes, Codes, List.all_eq_true]

theorem codes_join {v : View} {pos stride n k code : Nat}
    (x : Codes v pos stride n code) (y : Codes v (pos + n * stride) stride k code) :
    Codes v pos stride (n + k) code :=
  Proofs.Dwarf.Info.Packed.codes_join x y

end Silmaril.Dwarf.Info.Packed
