module

public import Silmaril.Apps.Sqlar.OneDir
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Frames
import Silmaril.Proofs.Apps.Sqlar.OneFile
import Silmaril.Proofs.Apps.Sqlar.Put

public section
namespace Silmaril.Proofs.Apps.Sqlar.OneDir
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.OneDir

theorem directory_cache {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {d : Member} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (mem : d ∈ a)
    (dir : d.content = .directory) :
    ∃ packed, Frames.cache frames d.name = some ⟨d.row.mode, d.row.mtime, .directory, packed⟩ := by
  have hit : Except.ok d ∈ frames.map Frames.Frame.archived := by
    rw [OneFile.archived_order adm]
    exact List.mem_map.mpr ⟨d, mem, rfl⟩
  obtain ⟨f, hf, ok⟩ := List.mem_map.mp hit
  obtain ⟨row, content⟩ := admit_preserves ok
  have bound := Frames.lookup hf (Frames.decode_sound dec).2.2.2.2.1
  refine ⟨f.packed, ?_⟩
  rw [← dir, content]
  simpa [Member.name, row, Frames.Frame.source] using bound

private theorem dedup (k : String) (ks : List String) (same : ∀ x ∈ ks, x = k) :
    (k :: ks).eraseDups = [k] := by
  rw [List.eraseDups_cons, List.filter_eq_nil_iff.mpr (by simpa using same)]
  rfl

private theorem layout (old : Cache) (k : String) (ks : List String)
    (flat : OneFile.Flat k) (explicitDir : isDir old k)
    (children : ∀ x ∈ ks, ∃ leaf, x.splitOn "/" = [k, leaf] ∧ isDir old x = false)
    (notLink : ∀ x ∈ k :: ks, FlatFiles.linkKey old x = false) :
    phases old (k :: ks) = ⟨[k], [k], ks, [k]⟩ := by
  have stable : FlatFiles.order old (k :: ks) = k :: ks := by
    unfold FlatFiles.order
    rw [List.filter_eq_self.mpr (by simpa using notLink), List.filter_eq_nil_iff.mpr (by simpa using notLink)]
    exact List.append_nil _
  have tops : ((k :: ks).map fun x => (x.splitOn "/").headD "").eraseDups = [k] := by
    rw [List.map_cons, flat]
    apply dedup
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, parts, _⟩ := children y hy
    simp [parts]
  have dirs : ((k :: ks).flatMap fun x =>
      parents (x.splitOn "/") ++ if isDir old x then [x] else []).eraseDups = [k] := by
    rw [List.flatMap_cons, flat, ite_eq_left explicitDir]
    apply dedup
    intro x hx
    obtain ⟨y, hy, hv⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, parts, regular⟩ := children y hy
    simpa [parts, regular, parents, List.range_succ] using hv
  have keep : ks.filter (fun x => !isDir old x) = ks := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨_, _, file⟩ := children x hx
    simp [file]
  unfold phases
  rw [stable, tops, dirs]
  simp [explicitDir, keep]

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {d : Member} {xs : Archive}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (pick : a.filter (selected q) = d :: xs) (profile : Profile d xs) :
    p.write = d :: xs ∧ p.edit = {} ∧ effects p = packet [] [] ((d :: xs).map Member.name) ∧
    Ready (Frames.cache frames) d xs := by
  obtain ⟨tree, _, _, _, _, eq⟩ := (plan_iff ..).mp hp
  have write : p.write = d :: xs := by simp [eq, live, proposal, op, extracted, pick]
  have edit : p.edit = {} := by simp [eq, live, proposal, op, edits]
  refine ⟨write, edit, by simp [effects, write, edit, instructions], ?_⟩
  obtain ⟨flat, _, dir, shapes⟩ := profile
  have mem : ∀ m ∈ d :: xs, m ∈ a := by
    rw [← pick]
    exact fun _ hm => (List.mem_filter.mp hm).1
  obtain ⟨packed, bound⟩ := directory_cache dec adm (mem _ (by simp)) dir
  have files : ∀ m ∈ xs, ∃ b packed, m.content = .file b ∧
      Frames.cache frames m.name = some ⟨m.row.mode, m.row.mtime, .file b, packed⟩ := by
    intro m hm
    obtain ⟨_, b, _, _, _, content⟩ := shapes m hm
    obtain ⟨_, _, f, _, _, _, _, cached, _⟩ := OneFile.file_frame dec adm (mem m (by simp [hm])) content
    exact ⟨b, f.packed, content, cached⟩
  refine ⟨?_, ?_, ⟨dir, packed, bound⟩, files⟩
  · apply layout _ d.name _ flat (by simp [isDir, bound])
    · intro k hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      obtain ⟨leaf, _, path, _⟩ := shapes m hm
      obtain ⟨_, _, _, cached⟩ := files m hm
      exact ⟨leaf, path, by simp [isDir, cached]⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · simp [FlatFiles.linkKey, bound]
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
        obtain ⟨_, _, _, cached⟩ := files m hm
        simp [FlatFiles.linkKey, cached]
  · rw [← pick]
    exact (List.filter_sublist.map Member.name).nodup (tree_keys tree)

theorem off_file (old : Cache) (s : OneFile.Progress) (fs : Vfs)
    {n k : String} (ne : n ≠ k) : file old s fs k n = fs n := by
  cases h : old k with
  | none => simp [file, h]
  | some src =>
    obtain ⟨mode, time, content, packed⟩ := src
    cases content <;> simp [file, h, OneFile.applyAt, ne]

theorem outside (old : Cache) (fs : Vfs) (ks : List String) {k : String}
    (h : k ∉ ks) : ks.foldl (file old .installed) fs k = fs k := by
  induction ks generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, off_file _ _ _ h.1]

theorem wrote {old : Cache} {m : Member} {bytes packed : ByteArray}
    (content : m.content = .file bytes)
    (bound : old m.name = some ⟨m.row.mode, m.row.mtime, .file bytes, packed⟩)
    (ks : List String) (unique : ks.Nodup) (mem : m.name ∈ ks) (fs : Vfs)
    (fresh : fs m.name = none) :
    ks.foldl (file old .installed) fs m.name = some m.node := by
  induction ks generalizing fs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨other, rest⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | hm
    · rw [outside _ _ _ other]
      have mask : m.row.mode &&& 511 = m.row.mode % 512 := Nat.and_two_pow_sub_one_eq_mod _ 9
      simp [file, bound, OneFile.applyAt, fresh, OneFile.steps, OneFile.step, Member.node, content, mask]
    · have ne : m.name ≠ x := fun eq => other (eq ▸ hm)
      apply ih rest hm
      rwa [off_file _ _ _ ne]

private theorem fresh_key {fs : Vfs} {ms : Archive} {m : Member} (h : Fresh fs ms) (hm : m ∈ ms) :
    fs m.name = none :=
  h _ (List.any_eq_true.mpr ⟨m, hm, by simp⟩)

theorem refusal {old : Cache} {d : Member} {xs : Archive} (ready : Ready old d xs)
    (fs : Vfs) (reserved : List String) (s : OneDir.Stage)
    (bad : fs d.name ≠ none ∨ d.name ∈ reserved ∨ s = .beforeCreate) :
    run old fs reserved ((d :: xs).map Member.name) s = fs := by
  simp only [run, ready.layout]
  rcases bad with occupied | denied | rfl <;> simp_all [FlatFiles.free]

theorem finalized {old : Cache} {d : Member} {xs : Archive} (ready : Ready old d xs)
    {q : Request} {a disk : Archive} {p : Plan} (hp : plan q a disk = .ok p)
    (write : p.write = d :: xs) (fs : Vfs) (reserved : List String)
    (fresh : Fresh fs p.write) (allowed : d.name ∉ reserved) (s : Finalize) :
    let result := run old fs reserved (p.write.map Member.name) (.finalize s)
    (∀ m ∈ xs, result m.name = install fs p.write m.name) ∧
    (∀ k, k ∉ p.write.map Member.name → result k = fs k) ∧
    result d.name = match s with
      | .chmodError => some privateDir
      | .timeError => some ⟨.directory, some (d.row.mode % 512), none⟩
      | .installed => install fs p.write d.name := by
  have dmem : d ∈ p.write := by simp [write]
  have empty := fresh_key fresh dmem
  have free : FlatFiles.free fs reserved [d.name] := by simp [FlatFiles.free, empty, allowed]
  obtain ⟨absent, unique⟩ := List.nodup_cons.mp ready.unique
  obtain ⟨dir, _, dc⟩ := ready.directory
  let created := mkdir fs d.name
  let written := (xs.map Member.name).foldl (file old .installed) created
  have effect : run old fs reserved (p.write.map Member.name) (.finalize s) =
      metadata old s written d.name := by
    simp only [run, write, ready.layout, free, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [effect]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have key : m.name ∈ xs.map Member.name := List.mem_map.mpr ⟨m, hm, rfl⟩
    have ne : m.name ≠ d.name := fun h => absent (h ▸ key)
    have mem : m ∈ p.write := by simp [write, hm]
    obtain ⟨_, _, content, bound⟩ := ready.children m hm
    have vacancy : created m.name = none := by simp [created, mkdir, ne, fresh_key fresh mem]
    have node : written m.name = some m.node := wrote content bound _ unique key _ vacancy
    simp [metadata, dc, ne, node, install_member hp fs mem]
  · intro k hk
    simp only [write, List.map_cons, List.mem_cons, not_or] at hk
    simp [metadata, dc, hk.1, written, outside old created _ hk.2, created, mkdir]
  · have pending : written d.name = some privateDir := by
      unfold written
      rw [outside old created _ absent]
      simp [created, mkdir, empty]
    have mask : d.row.mode &&& 511 = d.row.mode % 512 := Nat.and_two_pow_sub_one_eq_mod _ 9
    cases s <;> simp [metadata, dc, pending, OneFile.step, mask, install_member hp fs dmem,
      Member.node, dir, privateDir]

theorem first_write_error {old : Cache} {d m : Member} {xs : Archive}
    (ready : Ready old d (m :: xs)) {bytes : ByteArray} (content : m.content = .file bytes)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs (d :: m :: xs))
    (allowed : d.name ∉ reserved) (n : Nat) :
    let result := run old fs reserved ((d :: m :: xs).map Member.name) (.firstWriteError n)
    result d.name = some privateDir ∧
    result m.name = some ⟨.file (bytes.extract 0 n), some 384, none⟩ ∧
    (∀ x ∈ xs, result x.name = none) ∧
    (∀ k, k ≠ d.name → k ≠ m.name → result k = fs k) := by
  have empty := fresh_key (m := d) fresh (by simp)
  have vacancy := fresh_key (m := m) fresh (by simp)
  have free : FlatFiles.free fs reserved [d.name] := by simp [FlatFiles.free, empty, allowed]
  have unique := ready.unique
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at unique
  have ne := unique.1.1
  obtain ⟨b, _, hb, bound⟩ := ready.children m (by simp)
  have eq := Content.file.inj (hb.symm.trans content)
  let created := mkdir fs d.name
  let cut := file old (.writeError n) created m.name
  have effect : run old fs reserved ((d :: m :: xs).map Member.name) (.firstWriteError n) =
      cut := by
    simp only [run, ready.layout, free, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have unchanged : ∀ k, k ≠ d.name → k ≠ m.name → cut k = fs k := by
    intro k nd nm
    simp [cut, off_file _ _ _ nm, created, mkdir, nd]
  rw [effect]
  refine ⟨?_, ?_, ?_, unchanged⟩
  · simp [cut, off_file _ _ _ ne, created, mkdir, empty]
  · simp [cut, file, bound, OneFile.steps, OneFile.applyAt, OneFile.step,
      created, mkdir, Ne.symm ne, vacancy, eq]
  · intro x hx
    have key : x.name ∈ xs.map Member.name := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [unchanged _ (fun h => unique.1.2 (h ▸ key)) (fun h => unique.2.1 (h ▸ key))]
    exact fresh_key fresh (by simp [hx])

private theorem only_parent (d leaf k : List Char) (top : '/' ∉ d) (base : '/' ∉ leaf)
    (h : k ++ ['/'] <+: d ++ '/' :: leaf) : k = d := by
  obtain ⟨tail, eq⟩ := h
  simp only [List.append_assoc, List.singleton_append] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨gap, hd, ht⟩ | ⟨gap, hk, ht⟩
  · cases gap with
    | nil => simpa using hd.symm
    | cons x xs => simp_all
  · cases gap with
    | nil => simpa using hk
    | cons x xs => simp_all

private theorem covered {d : Member} {xs : Archive} (profile : Profile d xs)
    {k : String} (hk : footprint (d :: xs) k) : k ∈ (d :: xs).map Member.name := by
  obtain ⟨_, top, _, children⟩ := profile
  obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp hk
  simp only [Bool.or_eq_true, beq_iff_eq, String.startsWith_string_iff, String.toList_append] at hit
  rcases hit with rfl | ancestor
  · exact List.mem_map.mpr ⟨m, hm, rfl⟩
  rcases List.mem_cons.mp hm with rfl | child
  · exact False.elim (top (ancestor.subset (by simp)))
  obtain ⟨leaf, _, _, path, base, _⟩ := children _ child
  rw [path, String.toList_append, String.toList_append, List.append_assoc] at ancestor
  have eq := only_parent _ _ _ top base ancestor
  simp [String.toList_injective eq]

theorem success {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {d : Member} {xs : Archive}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (pick : a.filter (selected q) = d :: xs) (profile : Profile d xs)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write) (allowed : d.name ∉ reserved) :
    let result := run (Frames.cache frames) fs reserved (p.write.map Member.name) (.finalize .installed)
    result = install fs p.write ∧ (∀ m ∈ p.write, result m.name = some m.node) ∧
    (∀ k, k ∉ p.write.map Member.name → result k = fs k) := by
  obtain ⟨write, _, _, ready⟩ := planned dec adm hp op live pick profile
  obtain ⟨children, others, parent⟩ := finalized ready hp write fs reserved fresh allowed .installed
  have agreement : run (Frames.cache frames) fs reserved (p.write.map Member.name)
      (.finalize .installed) = install fs p.write := by
    funext k
    by_cases h : k ∈ p.write.map Member.name
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      rw [write, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact parent
      · exact children _ hm
    · have off : ¬footprint p.write k := by
        rw [write] at h ⊢
        exact fun hit => h (covered profile hit)
      simpa [install, off] using others k h
  refine ⟨agreement, ?_, others⟩
  intro m hm
  rw [agreement, install_member hp fs hm]

end Silmaril.Proofs.Apps.Sqlar.OneDir
