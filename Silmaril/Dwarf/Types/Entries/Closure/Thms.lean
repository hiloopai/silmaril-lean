module

public import Silmaril.Dwarf.Types.Entries.Closure.Defs
public import Silmaril.Dwarf.Types.Entries.Layout.Thms
public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Check
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Correspondence
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Reach
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Order
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Plan

/-! # Exact transitive storage closure -/

public section
namespace Silmaril.Dwarf.Types.Entries.Closure

open Info (Catalog Target)
variable {cat : Catalog} {roots : List Target} {d x : Target}

/-- Computational edges are exactly the uniquely resolved type references. -/
theorem links_iff : x ∈ links cat d ↔ Edge cat d x :=
  Proofs.Dwarf.Types.Entries.Closure.linked

/-- The finite search computes precisely unbounded reachability, even on cyclic graphs. -/
theorem discover_iff (hr : ∀ z ∈ roots, z ∈ catalogEntries cat) :
    d ∈ discover cat roots ↔ Reach cat roots d :=
  Proofs.Dwarf.Types.Entries.Closure.discovery hr

/-- Scheduling loses no entry and permits neither a later nor a self storage dependency. -/
theorem schedule_order {ds out : List Target} {n : Nat} (ok : schedule cat n ds = some out) :
    ds.Perm out ∧ out.Pairwise (fun d x => x ∉ needs cat d) ∧
      ∀ d ∈ out, d ∉ needs cat d :=
  Proofs.Dwarf.Types.Entries.Closure.order ok

/-- Existence of a strictly decreasing storage rank suffices. The caller
supplies neither the rank nor an order to the algorithm. -/
theorem schedule_complete {ds : List Target} {rank : Target → Nat}
    (hr : Ranked cat ds rank) : ∃ out, schedule cat ds.length ds = some out :=
  Proofs.Dwarf.Types.Entries.Closure.complete _ (Nat.le_refl _) hr

/-- Exact closure and eventual scheduling together. Pointer targets may form
cycles, and declarations need no invented sizes. -/
theorem plan_complete {rank : Target → Nat} (hr : ∀ z ∈ roots, z ∈ catalogEntries cat)
    (h : ∀ z, Reach cat roots z → ∀ y ∈ needs cat z, rank y < rank z) :
    ∃ ds, plan cat roots = some ds ∧ ∀ y, y ∈ ds ↔ Reach cat roots y :=
  Proofs.Dwarf.Types.Entries.Closure.complete_plan hr h

variable {info : Info.Context} {o : BitOrigin} {p : Info.Profile} {t : Table}
  {rs : Requests} {key : Nat → Nat} {ir : Compiler} {i expected : Nat}

/-- Root selection from a member or variable requires a real reference and unique target. -/
theorem typeOf_sound (h : typeOf cat d = .ok x) :
    d ∈ catalogEntries cat ∧ ∃ a ref, d.die.attribute 0x49 = some a ∧
      a.reference? = some ref ∧ Info.Resolved cat d.owner.header.id ref x :=
  Proofs.Dwarf.Types.Entries.Closure.type_of h

/-- Exact reachability, structural compliance and storage consistency. -/
theorem extract_sound (h : extract info roots o p = .ok t) : t.Complies info roots o p :=
  Proofs.Dwarf.Types.Entries.Closure.extraction h

/-- Independent compiler agreement is necessary and sufficient for comparison. -/
theorem Table.compare_iff :
    t.compare rs key ir = .ok () ↔ t.Binds rs key ∧ t.Agrees key ir :=
  Proofs.Dwarf.Types.Entries.Closure.comparison

/-- Roots, exact closure, checked layout and independent compiler observations. -/
theorem verify_sound {f : Table → Nat → Nat} (h : verify info rs o f ir p = .ok t) :
    t.Complies info (rs.map Prod.fst) o p ∧ t.Binds rs (f t) ∧ t.Agrees (f t) ir :=
  Proofs.Dwarf.Types.Entries.Closure.verification h

/-- Every requested root supports the original graph projection and traversal theorems. -/
theorem Table.Complies.root (hs : t.Complies info roots o p) (hb : t.Binds rs key)
    (ha : t.Agrees key ir)
    (hr : (d, expected) ∈ rs) :
    ∃ j, t.targets[j]? = some d ∧ t.graph.Correct j key ir.shapes expected :=
  Proofs.Dwarf.Types.Entries.Closure.root hs hb ha hr

/-- For a single decoded space every selected DIE belongs to a unit with exact
attribute payloads in the original section and a terminated abbreviation table. -/
theorem Table.Complies.bytes {sections : Info.Sections} {obj : Nat} {space : Info.Space}
    (h : t.Complies info roots o p)
    (decoded : Info.decode p info.endian sections obj space = .ok info.catalog.units) :
    ∃ data, sections space.sectionId = some data ∧ ∀ d ∈ t.targets.toList,
      d.die ∈ d.owner.entries ∧ Info.Payload.UnitBytes sections info.endian data d.owner :=
  Proofs.Dwarf.Types.Entries.Closure.bytes h decoded

variable {j : Nat} {c : Entries.Context}

/-- Equal compiler IDs cannot conflate distinct DIEs in the closure. -/
theorem Table.Agrees.injective (h : t.Agrees key ir) (hi : i < t.targets.size)
    (hj : j < t.targets.size) (he : key i = key j) : i = j :=
  Proofs.Dwarf.Types.Entries.Closure.injective h hi hj he

/-- Every nominal label and storage requirement agrees at the mapped compiler ID.
An incomplete referent has neither a storage size nor a fabricated alignment. -/
theorem Table.Describes.entry (h : t.Describes c) (hc : t.Agrees key ir)
    (hd : t.targets[i]? = some d) :
    ∃ shape fact, t.graph.lookup i = some shape ∧
      ir.shapes (key i) = some (shape.rename key) ∧ ir.facts (key i) = some fact ∧
      label? c d = some fact.label ∧ t.fact? i = some fact ∧
      PointerLink c d shape ∧
      match t.storage.sized.nodes[i]? with
      | none => fact.requirements = none ∧ shape.bytes = none ∧ t.storage.Opaque c d shape
      | some n => fact.requirements = some (n.alignment.bytes, n.slots.map
          Entries.Layout.Slot.requirement) ∧ n.shape = shape ∧ Sized t.storage.sized c d n :=
  Proofs.Dwarf.Types.Entries.Closure.entry h hc hd

/-- The original pointer edge, exact compiler referent ID, label and layout facts
agree even when the pointee is incomplete or the edge closes a cycle. -/
theorem Table.Describes.pointer {b : Nat} (h : t.Describes c) (hc : t.Agrees key ir)
    (hd : t.targets[i]? = some d) (hs : t.graph.lookup i = some (.pointer b (some j))) :
    c.type? d = some (some j) ∧ ir.shapes (key i) = some (.pointer b (some (key j))) ∧
    ∃ x f, t.targets[j]? = some x ∧ label? c x = some f.label ∧
      t.fact? j = some f ∧ ir.facts (key j) = some f :=
  Proofs.Dwarf.Types.Entries.Closure.pointer h hc hd hs

/-- No present storage link can disappear as an absent or void referent. -/
theorem Table.Describes.present {src : Target}
    (h : t.Describes c) (hd : t.targets[i]? = some d) (hs : src ∈ sources d)
    (has : (src.die.attribute 0x49).isSome) : ∃ j, c.type? src = some (some j) :=
  Proofs.Dwarf.Types.Entries.Closure.present h hd hs has

/-- Enlarging the root set preserves every reachable type. -/
theorem Reach.monotone {ts : List Target} (hr : ∀ z ∈ roots, z ∈ ts)
    (h : Reach cat roots x) : Reach cat ts x :=
  Proofs.Dwarf.Types.Entries.Closure.monotone hr h

/-- Reordering or repeating requests cannot change which types are extracted.
Dense numbering may change. -/
theorem Table.Complies.same_targets {ts : List Target} {u : Table}
    (a : t.Complies info roots o p) (b : u.Complies info ts o p)
    (hr : ∀ x, x ∈ roots ↔ x ∈ ts) : d ∈ t.targets.toList ↔ d ∈ u.targets.toList := by
  rw [a.2.2.2.1, b.2.2.2.1]
  exact ⟨Reach.monotone (fun x => (hr x).mp), Reach.monotone (fun x => (hr x).mpr)⟩

end Silmaril.Dwarf.Types.Entries.Closure
