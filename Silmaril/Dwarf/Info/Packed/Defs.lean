module

public import Silmaril.Dwarf.Info.Packed.Payload
public import Silmaril.Dwarf.Info.Packed.Header
public import Silmaril.Dwarf.Info.Packed.Widths

/-! # DWARF framing from packed pages -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Packed

/-- A reusable section view. Only the abbreviation section is expanded
during initialization. The Info image is needed only in statements. -/
structure Machine where
  info : View
  objectId : Nat
  space : Space
  tables : List Traversal.Table

def sections (info abbr : View) (sp : Space) : Sections :=
  fun k => if k == .abbrev then some abbr.image
    else if k == sp.sectionId then some info.image else none

def tables (p : Profile) (abbr : View) : Except Error (List Traversal.Table) :=
  match Traversal.scan p abbr.image with
  | .ok ts => .ok ts
  | .error _ => Traversal.scanWith true p abbr.image

def start (p : Profile) (info abbr : View) (obj : Nat) (sp : Space) : Except Error Machine :=
  (tables p abbr).map fun ts => ⟨info, obj, sp, ts⟩

/-- Interpretation in the original little-endian framing API. -/
def Machine.session (m : Machine) : Framing.Session :=
  ⟨.little, m.objectId, m.space, m.info.image, m.tables⟩

open Framing (Mark State Active)

/-- Use the original depth and tag transition, omitting decoded values. -/
def View.event (v : View) (pos : Nat) (a : Active) : Option (Mark × State) := do
  let (code, i) ← v.uleb a.header.stop pos
  if code = 0 then (Framing.transition a (.close pos i)).toOption
  else
    let d ← a.table.declarations.find? (·.code == code)
    let j ← v.attributes a.header i d.specs
    (Framing.transition a (.entry ⟨pos, j, none, code, d.tag, d.children, []⟩)).toOption

def Machine.read (m : Machine) (st : State) : Option (Mark × State) :=
  match st.active with
  | none => do
    let h ← m.info.header ⟨m.objectId, m.space, st.pos⟩
    let t ← m.tables.find? (·.extent.start == h.abbrevOffset)
    some (Framing.project (.header h), ⟨h.first, some ⟨h, t, 0⟩⟩)
  | some a =>
    if st.pos ≤ a.header.stop ∧ a.header.stop ≤ m.info.size then m.info.event st.pos a else none

/-- Failure supplies no boundary evidence. Also checks progress and
the original section extent when used on a raw restart state. -/
def Machine.step (m : Machine) (st : State) : Option (Mark × State) := do
  let (mark, next) ← m.read st
  if mark.extent.start = st.pos ∧ st.pos < next.pos ∧ mark.extent.stop = next.pos ∧
      next.pos ≤ m.info.size then some (mark, next) else none

/-- Record-bounded query. No accumulated values, marks or tree. Resume
a pending result with the returned state and its reachability proof. -/
def Machine.probe (m : Machine) (st : State) (count goal : Nat) :
    Option (Framing.Result × State) :=
  if goal < st.pos then none
  else if st.pos = m.info.size ∧ st.active.isNone then some (.answer none, st)
  else match count with
    | 0 => some (.pending, st)
    | n + 1 => do
      let (mark, next) ← m.step st
      if goal < next.pos then some (.answer (if goal = st.pos then some mark else none), next)
      else m.probe next n goal

/-- Pending means no answer yet. An answer speaks only about the
reached prefix, not the remainder of the section. -/
def Justified (s : Framing.Session) (goal : Nat) : Framing.Result → Prop
  | .pending => True
  | .answer x => Framing.Answered s goal x

end Silmaril.Dwarf.Info.Packed
