module

public import Silmaril.Formats.Sqlite.Vacuum.CatalogRowid.Defs
public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.CatalogRowid

public section
namespace Silmaril.Formats.Sqlite.Vacuum.CatalogRowid

/-- Header checks are definitionally all the remaining obligations of exact replay. -/
theorem transition_iff (a b : Supported) :
    InPlace.Transition a b ↔ b.observation = a.observation ∧ Headers a.image.header b.image.header :=
  Iff.rfl

variable {source output : Bytes} {input obs : ResolvedPlan.Metadata} {limits : BTree.Wire.Tree.Limits}
variable {before : ResolvedPlan.Verified source input limits} {into? : Option String}

/-- Each image's owner includes the current table root, independently of the other image. -/
theorem Profile.owner (s : Profile before) (i : Integrity.Resolved.Index)
    (hi : .index i ∈ before.plan.entries) :
    s.table.row = i.owner.row ∧ s.table.cols = i.owner.cols :=
  Proofs.Formats.Sqlite.Vacuum.CatalogRowid.owner s i hi

theorem Profile.catalog_keys (s : Profile before) :
    (keys before.db.observation).map some =
      before.snapshot.forest.objects.map (fun p => p.1.rowid.map Int64.toInt) := by
  have h := congrArg (List.map (Option.map Int64.toInt)) s.keyBinding
  simpa [keys, Supported.observation, List.map_map, Function.comp_def] using h

theorem Profile.assembly_roots (s : Profile before) :
    roots before.db = before.snapshot.forest.objects.map (·.2.assembly.root) := by
  have h := congrArg (List.map Integrity.Resolved.Slot.root) before.plan.covers
  rw [s.rootBinding]
  simpa [List.map_map, Function.comp_def, Integrity.Resolved.Entry.expected, Integrity.Resolved.actual] using h.symm

theorem Profile.roots_distinct (s : Profile before) : (roots before.db).Nodup :=
  s.rootBinding.symm ▸ before.plan.roots

variable (c : Candidate before output obs into?)

theorem Candidate.length_eq : before.db.observation.objects.length = c.after.db.observation.objects.length := by
  simpa [withoutKeys] using congrArg (fun o : Observation => o.objects.length) c.preserved.symm

theorem Candidate.rootMap_complete : c.rootMap.unzip = (roots before.db, roots c.after.db) :=
  List.unzip_zip (by simpa [roots, Supported.observation] using c.length_eq)

/-- The independently resolved owners correspond under the root map. -/
theorem Candidate.owner_roots (a b : Integrity.Resolved.Index)
    (ha : .index a ∈ before.plan.entries) (hb : .index b ∈ c.after.plan.entries) :
    (a.owner.row.rootPage, b.owner.row.rootPage) ∈ c.rootMap := by
  rw [← (c.old.owner a ha).1, ← (c.fresh.owner b hb).1]
  simp [Candidate.rootMap, c.old.rootBinding, c.fresh.rootBinding, c.old.entries,
    c.fresh.entries, Integrity.Resolved.Entry.object]

theorem Candidate.keyMap_complete :
    c.keyMap.unzip = (keys before.db.observation, keys c.after.db.observation) :=
  List.unzip_zip (by simpa [keys] using c.length_eq)

theorem Candidate.keyMap_cases :
    c.keyMap = [(2,1)] ∨ c.keyMap = [(2,1),(3,2)] ∨ c.keyMap = [(1,1),(3,2)] := by
  rcases c.gap with ⟨hx, hy⟩ | ⟨hx | hx, hy⟩ <;> simp [Candidate.keyMap, hx, hy]

/-- At each position the signed key map returns the one-based rank. Every
other entry field agrees, including the complete ordered table or index contents. -/
theorem Candidate.at_position (j : Nat) {a b : CatalogEntry}
    (ha : before.db.observation.objects[j]? = some a)
    (hb : c.after.db.observation.objects[j]? = some b) :
    List.lookup a.rowid.toInt c.keyMap = some b.rowid.toInt ∧ b.rowid.toInt = (↑(j+1) : Int) ∧
      b = { a with rowid := b.rowid } :=
  Proofs.Formats.Sqlite.Vacuum.CatalogRowid.at_position c j ha hb

theorem Candidate.contents :
    c.after.db.observation.objects.map CatalogEntry.contents? =
      before.db.observation.objects.map CatalogEntry.contents? := by
  have h := congrArg (fun o : Observation => o.objects.map CatalogEntry.contents?) c.preserved
  simpa [withoutKeys, List.map_map, Function.comp_def] using h

theorem Candidate.mode :
    WholePlan.modeOf c.after.db.image.header = WholePlan.modeOf before.db.image.header :=
  c.fresh.ordinary.1.trans c.old.ordinary.1.symm

theorem Candidate.metadata :
    { c.after.db.observation with objects := [] } = { before.db.observation with objects := [] } :=
  congrArg (fun o : Observation => { o with objects := [] }) c.preserved

theorem Candidate.not_partial : keys c.after.db.observation ≠ [1,3] := by
  rcases c.gap with ⟨_, hy⟩ | ⟨_, hy⟩ <;> simp [hy]

theorem Candidate.not_exact : ¬ InPlace.Transition before.db c.after.db := by
  intro h
  have eq := congrArg keys h.1
  rcases c.gap with ⟨hx, hy⟩ | ⟨hx | hx, hy⟩ <;> simp [hx, hy] at eq

theorem reject_into (path : String) : replay before output obs (some path) = .error .into :=
  rfl

end Silmaril.Formats.Sqlite.Vacuum.CatalogRowid
