module

public import Silmaril.Formats.Sqlite.Vacuum.CatalogOrder.Defs
public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.CatalogOrder

public section
namespace Silmaril.Formats.Sqlite.Vacuum.CatalogOrder

open ResolvedPlan (Metadata Verified)
variable {source output : Bytes} {input obs : Metadata} {limits : BTree.Wire.Tree.Limits}
  {v before : Verified source input limits} {into? : Option String}

theorem slots_length (v : Verified source input limits) :
    (slots v).length = v.plan.entries.length ∧ (slots v).length = v.snapshot.forest.objects.length := by
  simp [slots, v.plan.coverage.length_eq]

/-- Neither filter can reorder signed source keys. -/
theorem Profile.increasing (h : Profile v) (p : Slot → Bool) :
    ((slots v).filter p).Pairwise (fun a b => a.signed < b.signed) := by
  have hd : dense.Pairwise (· < ·) := by decide
  exact List.Pairwise.filter p (List.pairwise_map.mp (h.2.1.symm ▸ hd))

theorem grouped_perm (xs : List Slot) : (grouped xs).Perm xs :=
  List.filter_append_perm _ _

/-- The root and complete records come from the assembly at this position.
Plan.index_owner supplies the same-image owner of every index entry. -/
theorem Profile.binding (h : Profile v) (i : Nat) (hs : i < (slots v).length)
    (hp : i < v.snapshot.forest.objects.length) (he : i < v.plan.entries.length) :
    let s := (slots v)[i]
    let p := v.snapshot.forest.objects[i]
    let e := v.plan.entries[i]
    Integrity.Resolved.Matches v.plan.schema p e ∧ p.1.rowid = some s.key ∧
    s.root = p.2.assembly.root ∧ s.identity =
      ⟨e.object.row.type, e.object.row.name, e.object.row.tableName, e.object.row.sql,
        e.object.definition, columns e, WholePlan.contents p.2.assembly⟩ :=
  Proofs.Formats.Sqlite.Vacuum.CatalogOrder.binding h i hs hp he

/-- No slot is dropped at either end of the zip. -/
theorem Candidate.projections (c : Candidate before output obs into?) :
    c.pairs.map Prod.fst = grouped (slots before) ∧ c.pairs.map Prod.snd = slots c.after :=
  Proofs.Formats.Sqlite.Vacuum.CatalogOrder.projections c

/-- Both sides exhaust 1–7 exactly once. Only the target side must be increasing. -/
theorem Candidate.keys (c : Candidate before output obs into?) :
    (c.keyMap.map Prod.fst).Perm dense ∧ c.keyMap.map Prod.snd = dense :=
  Proofs.Formats.Sqlite.Vacuum.CatalogOrder.keys c

/-- The source slot is selected by stable partition and the target key by rank.
The two lookups may use different keys. -/
theorem Candidate.position (c : Candidate before output obs into?) (i : Nat) (hi : i < c.pairs.length) :
    let (a, b) := c.pairs[i]
    (grouped (slots before))[i]? = some a ∧ (slots c.after)[i]? = some b ∧
    b.signed = (i : Int) + 1 ∧ a.identity = b.identity ∧
    lookup (slots before) a.signed = some a ∧ lookup (slots c.after) b.signed = some b :=
  Proofs.Formats.Sqlite.Vacuum.CatalogOrder.position c i hi

/-- Complete table rows or index records in the actual raw observation.
The only field replaced on the matched row is its catalog key. -/
theorem Candidate.raw_at (c : Candidate before output obs into?) (i : Nat) (hi : i < c.pairs.length) :
    let (a, b) := c.pairs[i]
    a.raw ∈ before.db.observation.objects ∧
    c.after.db.observation.objects[i]? = some { a.raw with rowid := b.key } :=
  Proofs.Formats.Sqlite.Vacuum.CatalogOrder.raw_at c i hi

/-- The same SQL still denotes the same typed definition. -/
theorem Candidate.interpretation (c : Candidate before output obs into?) (sql : String) (d : Integrity.Definition) :
    c.after.plan.schema.interp sql = some d ↔ before.plan.schema.interp sql = some d :=
  Proofs.Formats.Sqlite.Vacuum.CatalogOrder.interpretation c sql d

/-- The verified output has checked pointer-map entries under its own forward claims. -/
theorem Candidate.mapped (c : Candidate before output obs into?) :
    Integrity.PointerMap.Agrees c.after.snapshot.free.image c.after.snapshot.claims
      (Integrity.WholeImage.edgesOf c.after.snapshot.forest.trees) :=
  Proofs.Formats.Sqlite.Vacuum.CatalogOrder.mapped c

/-- The entire old header obligation holds. The remaining condition of
TransitionAt is precisely the original ordered observation comparison. -/
theorem Candidate.transition_iff (c : Candidate before output obs into?) :
    InPlace.TransitionAt before.db c.after.db before.db.image.header.pageSize ↔
      c.after.db.observation = before.db.observation :=
  ⟨fun h => h.1, fun h => ⟨h, c.headers.2⟩⟩

end Silmaril.Formats.Sqlite.Vacuum.CatalogOrder
