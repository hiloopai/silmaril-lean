module

public import Silmaril.Formats.Sqlite.Sqlar.Plan
import Silmaril.Proofs.Formats.Sqlite.Sqlar.Core

public section
namespace Silmaril.Formats.Sqlite.Sqlar

theorem admit_iff (r : Row) (c : Content) :
    (∃ m, admit r c = .ok m) ↔ Valid r c := by
  unfold admit
  split <;> simp_all

theorem admit_preserves {r : Row} {c : Content} {m : Member} (h : admit r c = .ok m) :
    m.row = r ∧ m.content = c := by
  unfold admit at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

theorem file_readback (m : Member) {bytes stored : ByteArray}
    (hb : m.content = .file bytes) (hs : m.row.data = .blob stored) :
    m.row.sz = bytes.size ∧
      (if usePacked m then Silmaril.Formats.Compression.zlibDecompress stored
        else some stored) = some bytes :=
  Proofs.Formats.Sqlite.Sqlar.file_readback m hb hs

theorem list_observation {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) (ho : q.op = .list) :
    p.edit = {} ∧ p.write = [] ∧ p.lines = (a.filter (selected q)).map (listing q) :=
  Proofs.Formats.Sqlite.Sqlar.list_observation h ho

theorem content_unique {r : Row} {b c : Content}
    (h : Valid r b) (k : Valid r c) : b = c :=
  Proofs.Formats.Sqlite.Sqlar.content_unique h k

theorem member_component (m : Member) (s : String) (h : s ∈ m.name.splitOn "/") :
    component s := by
  have hp := m.valid.1
  simp only [relative, Bool.and_eq_true, List.all_eq_true] at hp
  exact hp.2 s h

theorem installable_link (a : Archive) (m : Member) (t : String)
    (h : installable a m) (hc : m.content = .link t) :
    relative t ∧ ∃ n ∈ a, n.isFile ∧ n.name = targetName m.name t := by
  simpa [installable, hc, List.any_eq_true] using h

theorem update_put (q : Request) (a disk : Archive) (m : Member) (h : q.op = .update) :
    m ∈ (edits q a disk).put ↔ m ∈ disk ∧ unchanged a m = false := by
  simp [edits, h]

theorem apply_mem (e : Edit) (a : Archive) (m : Member) :
    m ∈ e.apply a ↔ (m ∈ a ∧ e.keeps m.name) ∨ m ∈ e.put := by
  simp [Edit.apply]

theorem kept (e : Edit) (a : Archive) (m : Member) (h : e.keeps m.name) :
    m ∈ e.apply a ↔ m ∈ a :=
  Proofs.Formats.Sqlite.Sqlar.kept e a m h

theorem frame {Extra : Type} (db : Database Extra) (e : Edit) :
    (db.apply e).unrelated = db.unrelated ∧ (db.apply e).archive = e.apply db.archive :=
  ⟨rfl, rfl⟩

theorem plan_iff (q : Request) (a disk : Archive) (p : Plan) :
    plan q a disk = .ok p ↔
      Tree a ∧ Tree disk ∧ selectorsOK q a ∧ Tree ((edits q a disk).apply a) ∧
      (extracted q a).all (installable (extracted q a)) ∧
      p = (if q.dryrun then preview q (proposal q a disk) else proposal q a disk) :=
  Proofs.Formats.Sqlite.Sqlar.plan_iff q a disk p

theorem plan_safe {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) :
    Tree (p.edit.apply a) ∧
      ∀ m ∈ p.write, q.op = .extract ∧ m ∈ a ∧ selected q m ∧ installable p.write m :=
  Proofs.Formats.Sqlite.Sqlar.plan_safe h

theorem dryrun_no_effects {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) (hd : q.dryrun) :
    p.edit = {} ∧ p.write = [] := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (plan_iff ..).mp h
  simp [hd, preview]

theorem install_preserves_existing {fs : Vfs} {a : Archive} (h : Fresh fs a)
    (name : String) (hn : fs name ≠ none) : install fs a name = fs name := by
  have ht : ¬footprint a name := fun hp => hn (h name hp)
  simp [install, ht]

theorem replay_file {name : String} {mode : Nat} {t : Int}
    {bytes candidate : ByteArray} {compress : Bool} {m : Member}
    (h : fromDisk name mode t (.file bytes) candidate compress = .ok m) :
    m.content = .file bytes ∧
      m.row = ⟨name, mode, t, bytes.size, .blob (if usePacked m then candidate else bytes)⟩ :=
  Proofs.Formats.Sqlite.Sqlar.replay_file h

theorem put_source {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) {m : Member} (hm : m ∈ p.edit.put) :
    q.op.adds ∧ m ∈ disk :=
  Proofs.Formats.Sqlite.Sqlar.put_source h hm

theorem install_member {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) (fs : Vfs) {m : Member} (hm : m ∈ p.write) :
    install fs p.write m.name = some m.node :=
  Proofs.Formats.Sqlite.Sqlar.install_member h fs hm

theorem create_result (q : Request) (a disk : Archive) (ho : q.op = .create) :
    (edits q a disk).apply a = disk :=
  Proofs.Formats.Sqlite.Sqlar.create_result q a disk ho

theorem remove_result (q : Request) (a disk : Archive) (m : Member) (ho : q.op = .remove) :
    m ∈ (edits q a disk).apply a ↔ m ∈ a ∧ selected q m = false :=
  Proofs.Formats.Sqlite.Sqlar.remove_result q a disk m ho

/-- A successful plan, interpreted on fresh paths, respects both frames and
installs the selected members with their projected permissions and mtimes. -/
theorem execution {Extra : Type} (db : Database Extra) (fs : Vfs)
    {q : Request} {disk : Archive} {p : Plan}
    (h : plan q db.archive disk = .ok p) (fresh : Fresh fs p.write) :
    (db.apply p.edit).unrelated = db.unrelated ∧ Tree (db.apply p.edit).archive ∧
    (∀ m, p.edit.keeps m.name → (m ∈ (db.apply p.edit).archive ↔ m ∈ db.archive)) ∧
    (∀ name, fs name ≠ none → install fs p.write name = fs name) ∧
    (∀ m ∈ p.write, m ∈ db.archive ∧ install fs p.write m.name = some m.node) :=
  ⟨rfl, (plan_safe h).1, kept p.edit db.archive, install_preserves_existing fresh,
    fun m hm => ⟨((plan_safe h).2 m hm).2.1, install_member h fs hm⟩⟩

end Silmaril.Formats.Sqlite.Sqlar
