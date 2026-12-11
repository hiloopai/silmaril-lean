module

public import Silmaril.Formats.Sqlite.Sqlar.Plan

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar
open Silmaril.Formats.Sqlite.Sqlar

theorem file_unique {b c d : ByteArray} (h : fileData b d) (k : fileData c d)
    (len : b.size = c.size) : b = c := by
  rcases h with rfl | ⟨hb, db⟩ <;> rcases k with rfl | ⟨hc, dc⟩
  · rfl
  · omega
  · omega
  · exact Option.some.inj (db.symm.trans dc)

theorem content_unique {r : Row} {b c : Content}
    (h : Valid r b) (k : Valid r c) : b = c := by
  have hb := h.2.2.2
  have hc := k.2.2.2
  cases b <;> cases c <;> simp only [represents] at hb hc
  all_goals try omega
  · cases hd : r.data <;> simp only [hd, and_false] at hb hc
    exact congrArg Content.file (file_unique hb.2.2 hc.2.2 (by omega))
  · rfl
  · exact congrArg Content.link (Data.text.inj (hb.2.2.1.symm.trans hc.2.2.1))

theorem plan_iff (q : Request) (a disk : Archive) (p : Plan) :
    plan q a disk = .ok p ↔
      Tree a ∧ Tree disk ∧ selectorsOK q a ∧ Tree ((edits q a disk).apply a) ∧
      (extracted q a).all (installable (extracted q a)) ∧
      p = (if q.dryrun then preview q (proposal q a disk) else proposal q a disk) := by
  unfold plan
  simp only [show (proposal q a disk).edit = edits q a disk from rfl,
    show (proposal q a disk).write = extracted q a from rfl]
  grind

theorem plan_safe {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) :
    Tree (p.edit.apply a) ∧
      ∀ m ∈ p.write, q.op = .extract ∧ m ∈ a ∧ selected q m ∧ installable p.write m := by
  obtain ⟨ha, _, _, he, hw, rfl⟩ := (plan_iff ..).mp h
  split
  · have eq : a.filter (fun _ => true) = a := List.filter_eq_self.mpr (by simp)
    simpa [preview, Edit.apply, Edit.keeps, eq] using ha
  · refine ⟨he, ?_⟩
    intro m hm
    change m ∈ extracted q a at hm
    have ht := List.all_eq_true.mp hw m hm
    unfold extracted at hm
    split at hm
    · exact ⟨by assumption, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2, ht⟩
    · simp at hm

theorem kept (e : Edit) (a : Archive) (m : Member) (h : e.keeps m.name) :
    m ∈ e.apply a ↔ m ∈ a := by
  have hn : m ∉ e.put := by
    intro hm
    have : e.put.any (fun n => n.name == m.name) := List.any_eq_true.mpr ⟨m, hm, by simp⟩
    simp [Edit.keeps, this] at h
  simp [Edit.apply, h, hn]

theorem replay_file {name : String} {mode : Nat} {t : Int}
    {bytes candidate : ByteArray} {compress : Bool} {m : Member}
    (h : fromDisk name mode t (.file bytes) candidate compress = .ok m) :
    m.content = .file bytes ∧
      m.row = ⟨name, mode, t, bytes.size, .blob (if usePacked m then candidate else bytes)⟩ := by
  simp only [fromDisk, admit] at h
  split at h
  · cases Except.ok.inj h
    simp only [usePacked, storedSize, Int.toNat_natCast, storage]
    split <;> simp_all
  · cases h

theorem put_source {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) {m : Member} (hm : m ∈ p.edit.put) :
    q.op.adds ∧ m ∈ disk := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (plan_iff ..).mp h
  split at hm
  · simp [preview] at hm
  · change m ∈ (edits q a disk).put at hm
    cases ho : q.op <;> simp_all [edits, Op.adds]

private theorem lookup_member (a : Archive) (m : Member) (hm : m ∈ a)
    (ha : a.Pairwise (fun x y => compatible x y = true)) :
    a.find? (fun n => n.name == m.name) = some m := by
  induction a with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · obtain ⟨hx, hs⟩ := List.pairwise_cons.mp ha
      have neq := hx m hm
      simp only [compatible, Bool.and_eq_true, bne_iff_ne] at neq
      simp [neq.1.1, ih hm hs]

theorem install_member {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) (fs : Vfs) {m : Member} (hm : m ∈ p.write) :
    install fs p.write m.name = some m.node := by
  obtain ⟨ha, _, _, _, _, hp⟩ := (plan_iff ..).mp h
  have ho := ((plan_safe h).2 m hm).1
  have hpw : p.write = a.filter (selected q) := by
    rw [hp] at hm ⊢
    split at hm
    · simp [preview] at hm
    · simp_all [proposal, extracted]
  have hw : p.write.Pairwise (fun x y => compatible x y = true) := by
    rw [hpw]
    exact ha.2.2.filter _
  have hf : footprint p.write m.name := List.any_eq_true.mpr ⟨m, hm, by simp⟩
  simp [install, hf, lookup_member p.write m hm hw]

theorem create_result (q : Request) (a disk : Archive) (ho : q.op = .create) :
    (edits q a disk).apply a = disk := by
  simp only [edits, ho, Edit.apply]
  have he : a.filter (fun x => (Edit.mk (a.map Member.name) disk).keeps x.name) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have : x.name ∈ a.map Member.name := List.mem_map.mpr ⟨x, hx, rfl⟩
    simp [Edit.keeps, this]
  rw [he, List.nil_append]

theorem remove_result (q : Request) (a disk : Archive) (m : Member) (ho : q.op = .remove) :
    m ∈ (edits q a disk).apply a ↔ m ∈ a ∧ selected q m = false := by
  have same : ∀ n : Member, n.name = m.name → selected q n = selected q m := by
    intro n hn
    simp only [selected, hn]
  simp [edits, ho, Edit.apply, Edit.keeps]
  grind

theorem file_readback (m : Member) {bytes stored : ByteArray}
    (hb : m.content = .file bytes) (hs : m.row.data = .blob stored) :
    m.row.sz = bytes.size ∧
      (if usePacked m then Silmaril.Formats.Compression.zlibDecompress stored
        else some stored) = some bytes := by
  have h := m.valid.2.2.2
  simp only [hb, represents, hs] at h
  obtain ⟨_, size, raw | ⟨lt, decoded⟩⟩ := h
  · simp [usePacked, storedSize, hs, size, raw]
  · simp [usePacked, storedSize, hs, size, lt, decoded]

theorem list_observation {q : Request} {a disk : Archive} {p : Plan}
    (h : plan q a disk = .ok p) (ho : q.op = .list) :
    p.edit = {} ∧ p.write = [] ∧ p.lines = (a.filter (selected q)).map (listing q) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (plan_iff ..).mp h
  split <;> simp [preview, proposal, edits, extracted, ho]

end Silmaril.Proofs.Formats.Sqlite.Sqlar
