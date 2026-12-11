module

public import Silmaril.Apps.Sqlar.Parents
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.OneDir
import Silmaril.Proofs.Apps.Sqlar.OneFile
import Silmaril.Proofs.Apps.Sqlar.Put

public section
namespace Silmaril.Proofs.Apps.Sqlar.Parents
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar
open Silmaril.Apps.Sqlar.OneDir Silmaril.Apps.Sqlar.Parents

private theorem parents_cons (x y : String) (xs : List String) :
    parents (x :: y :: xs) = x :: (parents (y :: xs)).map (fun z => x ++ "/" ++ z) := by
  simp [parents, List.range_succ_eq_map, List.map_map, Function.comp_def]

private theorem prefix_step (x rest k : String) (flat : '/' ∉ x.toList) :
    (x ++ "/" ++ rest).startsWith (k ++ "/") ↔
      k = x ∨ ∃ t, k = x ++ "/" ++ t ∧ rest.startsWith (t ++ "/") := by
  simp only [String.startsWith_string_iff, String.toList_append]
  constructor
  · rintro ⟨suffix, eq⟩
    change (k.toList ++ ['/']) ++ suffix = (x.toList ++ ['/']) ++ rest.toList at eq
    simp only [List.append_assoc, List.singleton_append] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨gap, hx, ht⟩ | ⟨gap, hk, ht⟩
    · cases gap with
      | nil => exact .inl (String.toList_injective (by simpa using hx.symm))
      | cons c cs => simp_all
    · cases gap with
      | nil => exact .inl (String.toList_injective (by simpa using hk))
      | cons c cs =>
        obtain ⟨rfl, tail⟩ := List.cons.inj ht
        refine .inr ⟨String.ofList cs, String.toList_injective ?_, suffix, ?_⟩
        · simpa [List.append_assoc] using hk
        · simpa [List.append_assoc] using tail.symm
  · rintro (rfl | ⟨t, rfl, suffix, eq⟩)
    · exact ⟨rest.toList, rfl⟩
    · exact ⟨suffix, by simp [String.toList_append, ← eq, List.append_assoc]⟩

private theorem proper (parts : List String) (flat : ∀ x ∈ parts, '/' ∉ x.toList) (k : String) :
    k ∈ parents parts ↔ (String.intercalate "/" parts).startsWith (k ++ "/") := by
  induction parts generalizing k with
  | nil => simp [parents, String.startsWith_string_iff]
  | cons x xs ih =>
    have hx := flat x (by simp)
    cases xs with
    | nil =>
      simp only [String.intercalate_singleton, String.startsWith_string_iff, String.toList_append]
      have no : ¬ (k.toList ++ "/".toList <+: x.toList) := fun h => hx (h.subset (by simp))
      simpa [parents] using no
    | cons y ys =>
      have tail := ih (fun z hz => flat z (List.mem_cons_of_mem _ hz))
      rw [parents_cons, String.intercalate_cons_cons, prefix_step _ _ _ hx]
      simp only [List.mem_cons, List.mem_map, tail, eq_comm, and_comm]

theorem parent_iff {name : String} (h : Spelling name) (k : String) :
    k ∈ parents (name.splitOn "/") ↔ name.startsWith (k ++ "/") := by
  rw [proper _ h.2.2, h.2.1]

private theorem top_iff {name : String} (h : Spelling name) (k : String) :
    (name.splitOn "/").headD "" = k ↔
      (k = name ∨ name.startsWith (k ++ "/")) ∧ '/' ∉ k.toList := by
  obtain ⟨ne, eq, flat⟩ := h
  cases parts : name.splitOn "/" with
  | nil => contradiction
  | cons x xs =>
    have hx := flat x (by simp [parts])
    rw [parts] at eq
    cases xs with
    | nil =>
      simp only [String.intercalate_singleton] at eq
      subst name
      have no : ¬ x.startsWith (k ++ "/") := by
        rw [String.startsWith_string_iff, String.toList_append]
        exact fun h => hx (h.subset (by simp))
      simp [no, eq_comm]
      rintro rfl
      exact hx
    | cons y ys =>
      rw [String.intercalate_cons_cons] at eq
      rw [← eq, prefix_step x _ k hx]
      constructor
      · intro hit
        change x = k at hit
        subst k
        exact ⟨.inr (.inl rfl), hx⟩
      · rintro ⟨(rfl | rfl | ⟨_, rfl, _⟩), no⟩
        · simp at no
        · rfl
        · simp at no

private theorem dedup (xs : List String) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], dedup _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem ancestor_dir {a : Archive} (tree : Tree a) {m n : Member}
    (hm : m ∈ a) (hn : n ∈ a) (h : n.name.startsWith (m.name ++ "/")) :
    m.content = .directory := by
  let R := fun x y : Member => y.name.startsWith (x.name ++ "/") → x.content = .directory
  have self : ∀ x ∈ a, R x x := by
    intro x _ bad
    have le := (String.startsWith_string_iff.mp bad).length_le
    simp at le
    omega
  have both : a.Pairwise (fun x y => R x y ∧ R y x) := by
    apply tree.2.2.imp
    intro x y hc
    simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    unfold R
    grind
  exact List.Pairwise.forall_of_forall_of_flip self (both.imp fun h => h.1)
    (both.imp fun h => h.2) hm hn h

private theorem make_iff (old : Cache) (ks : List String) (k : String) :
    k ∈ (phases old ks).mkdir ↔
      (∃ x ∈ ks, k ∈ parents (x.splitOn "/")) ∨ (k ∈ ks ∧ isDir old k) := by
  simp only [phases, List.mem_mergeSort, List.mem_eraseDups, List.mem_flatMap,
    List.mem_append]
  grind

private theorem finish_iff (old : Cache) (ks : List String) (k : String) :
    k ∈ (phases old ks).finalize ↔ k ∈ (phases old ks).mkdir ∧ k ∈ ks := by
  simp [phases]

private theorem layout {ms a : Archive} {old : Cache}
    (tree : Tree a) (sub : ms.Sublist a) (regular : Regular ms)
    (cached : ∀ m ∈ ms, ∃ packed, old m.name = some ⟨m.row.mode, m.row.mtime, m.content, packed⟩) :
    Layout old ms (phases old (ms.map Member.name)) := by
  let ks := ms.map Member.name
  let l := phases old ks
  have tags : ∀ m ∈ ms, FlatFiles.linkKey old m.name = false ∧
      isDir old m.name = !m.isFile ∧ (isDir old m.name ↔ m.content = .directory) := by
    intro m hm
    obtain ⟨_, bind⟩ := cached m hm
    rcases (regular m hm).2 with dir | ⟨b, file⟩ <;>
      simp_all [isDir, Member.isFile, FlatFiles.linkKey]
  have stable : FlatFiles.order old ks = ks := by
    have no : ∀ k ∈ ks, FlatFiles.linkKey old k = false := by
      rintro k hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      exact (tags m hm).1
    unfold FlatFiles.order
    rw [List.filter_eq_self.mpr (by simpa using no), List.filter_eq_nil_iff.mpr (by simpa using no)]
    exact List.append_nil _
  have fileKeys : l.files = ks.filter (fun k => !isDir old k) := by simp [l, phases, stable]
  have inFile (k) : k ∈ l.files ↔ k ∈ ks ∧ ¬isDir old k := by simp [fileKeys]
  have inDir (k) : k ∈ l.mkdir ↔ footprint ms k ∧ k ∉ l.files := by
    rw [show k ∈ l.mkdir ↔ _ from make_iff old ks k, inFile]
    simp only [footprint, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨_, hx, parent⟩ | ⟨hk, dir⟩)
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
        have pref := (parent_iff (regular n hn).1 k).mp parent
        refine ⟨⟨n, hn, .inr pref⟩, ?_⟩
        rintro ⟨hk, notDir⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
        exact notDir ((tags m hm).2.2.mpr (ancestor_dir tree (sub.subset hm) (sub.subset hn) pref))
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
        exact ⟨⟨m, hm, .inl rfl⟩, fun h => h.2 dir⟩
    · rintro ⟨⟨m, hm, rfl | pref⟩, absent⟩
      · have key : m.name ∈ ks := List.mem_map.mpr ⟨m, hm, rfl⟩
        exact .inr ⟨key, by grind⟩
      · exact .inl ⟨m.name, List.mem_map.mpr ⟨m, hm, rfl⟩, (parent_iff (regular m hm).1 _).mpr pref⟩
  change Layout old ms l
  refine ⟨cached, ?_, ?_, inDir, ?_, ?_⟩
  · intro k
    simp only [l, phases, ks, List.map_map, Function.comp_def, List.mem_eraseDups, List.mem_map,
      footprint, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨m, hm, hit⟩
      obtain ⟨reach, flat⟩ := (top_iff (regular m hm).1 k).mp hit
      exact ⟨⟨m, hm, reach⟩, flat⟩
    · rintro ⟨⟨m, hm, reach⟩, flat⟩
      exact ⟨m, hm, (top_iff (regular m hm).1 k).mpr ⟨reach, flat⟩⟩
  · rw [fileKeys, show ks = ms.map Member.name from rfl, List.filter_map]
    congr 1
    apply List.filter_congr
    intro m hm
    simp [(tags m hm).2.1]
  · intro k
    rw [show k ∈ l.finalize ↔ k ∈ l.mkdir ∧ k ∈ ks from finish_iff old ks k, inDir, inFile]
    constructor
    · rintro ⟨⟨_, absent⟩, hk⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      exact ⟨m, hm, rfl, (tags m hm).2.2.mp (by grind)⟩
    · rintro ⟨m, hm, rfl, dir⟩
      exact ⟨⟨List.any_eq_true.mpr ⟨m, hm, by simp⟩, fun h => h.2 ((tags m hm).2.2.mpr dir)⟩,
        List.mem_map.mpr ⟨m, hm, rfl⟩⟩
  · have once : l.mkdir.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (dedup _)
    rw [fileKeys]
    exact ⟨once, List.filter_sublist.nodup ((sub.map Member.name).nodup (tree_keys tree)),
      (List.reverse_perm _).nodup_iff.mpr (List.filter_sublist.nodup once)⟩

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (regular : Regular (a.filter (selected q))) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    p.write = a.filter (selected q) ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
      Layout old p.write (phases old keys) := by
  obtain ⟨tree, _, _, _, _, eq⟩ := (plan_iff ..).mp hp
  have write : p.write = a.filter (selected q) := by simp [eq, live, proposal, op, extracted]
  have edit : p.edit = {} := by simp [eq, live, proposal, op, edits]
  refine ⟨write, edit, by simp [effects, edit, instructions], ?_⟩
  rw [write]
  apply layout tree List.filter_sublist regular
  intro m hm
  have mem := (List.mem_filter.mp hm).1
  rcases (regular m hm).2 with dir | ⟨b, file⟩
  · rw [dir]
    exact OneDir.directory_cache dec adm mem dir
  · obtain ⟨_, _, f, _, _, _, _, bound, _⟩ := OneFile.file_frame dec adm mem file
    rw [file]
    exact ⟨f.packed, bound⟩

theorem preflight {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name))) (fs : Vfs) (reserved : List String) :
    let free := FlatFiles.free fs reserved (phases old (ms.map Member.name)).top
    (free ↔ ∀ k, footprint ms k → '/' ∉ k.toList → fs k = none ∧ k ∉ reserved) ∧
      (¬free → ∀ s, run old fs reserved (ms.map Member.name) s = fs) := by
  constructor
  · simp [FlatFiles.free, List.all_eq_true, h.top, and_imp]
  · intro bad s
    simp [run, bad]

private theorem made (ks : List String) (fs : Vfs) (k : String) :
    ks.foldl mkdir fs k = if k ∈ ks ∧ fs k = none then some privateDir else fs k := by
  induction ks generalizing fs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases eq : k = x
    · subst x
      by_cases fresh : fs k = none <;> simp [mkdir, fresh]
    · simp [mkdir, eq]

private theorem off_metadata (old : Cache) (fs : Vfs) {k x : String} (ne : k ≠ x) :
    metadata old .installed fs x k = fs k := by
  cases h : old x with
  | none => simp [metadata, h]
  | some src =>
    obtain ⟨mode, time, content, packed⟩ := src
    cases content <;> simp [metadata, h, ne]

private theorem finished (old : Cache) (ks : List String) (unique : ks.Nodup) (fs : Vfs) (k : String) :
    ks.foldl (metadata old .installed) fs k =
      if k ∈ ks then metadata old .installed fs k k else fs k := by
  induction ks generalizing fs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨other, rest⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons, ih rest]
    by_cases eq : k = x
    · simp [eq, other]
    · simp only [List.mem_cons, eq, false_or, off_metadata old fs eq]
      split
      · have stay := off_metadata old fs eq
        generalize metadata old .installed fs x = prev at stay ⊢
        cases h : old k with
        | none => simp [metadata, h, stay]
        | some src =>
          obtain ⟨mode, time, content, packed⟩ := src
          cases content <;> simp [metadata, h, stay]
      · rfl

private theorem file_mem {old : Cache} {ms : Archive} {l : Phases} (h : Layout old ms l)
    {k : String} (hk : k ∈ l.files) : ∃ m ∈ ms, m.name = k ∧ ∃ b, m.content = .file b := by
  rw [h.files] at hk
  obtain ⟨m, hm, eq⟩ := List.mem_map.mp hk
  obtain ⟨hm, tag⟩ := List.mem_filter.mp hm
  refine ⟨m, hm, eq, ?_⟩
  cases e : m.content <;> simp_all [Member.isFile]

theorem implicit_iff {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name))) (k : String) :
    let l := phases old (ms.map Member.name)
    k ∈ l.mkdir ∧ k ∉ l.finalize ↔ footprint ms k ∧ k ∉ ms.map Member.name := by
  dsimp only
  rw [finish_iff, h.mkdir]
  have incl : k ∈ (phases old (ms.map Member.name)).files → k ∈ ms.map Member.name := by
    intro hit
    obtain ⟨m, hm, eq, _⟩ := file_mem h hit
    exact List.mem_map.mpr ⟨m, hm, eq⟩
  grind

theorem success {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Layout old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) :
    let result := run old fs reserved (p.write.map Member.name) (.finalize .installed)
    result = install fs p.write ∧
      (∀ k, footprint p.write k → k ∉ p.write.map Member.name → result k = some privateDir) := by
  let keys := p.write.map Member.name
  let l := phases old keys
  let created := l.mkdir.foldl mkdir fs
  let written := l.files.foldl (file old .installed) created
  let result := run old fs reserved keys (.finalize .installed)
  change Layout old p.write l at h
  have effect (k) : result k =
      if k ∈ l.finalize then metadata old .installed written k k else written k := by
    unfold result run
    change FlatFiles.free fs reserved (phases old keys).top at free
    simp only [free, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact finished _ _ h.once.2.2 _ _
  have pending (k) (mk : k ∈ l.mkdir) : written k = some privateDir := by
    obtain ⟨reach, no⟩ := (h.mkdir k).mp mk
    rw [show written k = created k from OneDir.outside _ _ _ no]
    simp [created, made, mk, fresh k reach]
  have implicitDir (k) (reach : footprint p.write k) (absent : k ∉ keys) :
      result k = some privateDir := by
    obtain ⟨mk, skip⟩ := (implicit_iff h k).mpr ⟨reach, absent⟩
    rw [effect, ite_eq_right skip, pending k mk]
  refine ⟨?_, implicitDir⟩
  change result = install fs p.write
  funext k
  by_cases child : k ∈ l.files
  · obtain ⟨m, hm, rfl, b, hc⟩ := file_mem h child
    have vacancy : fs m.name = none := fresh _ (List.any_eq_true.mpr ⟨m, hm, by simp⟩)
    have no : m.name ∉ l.mkdir := fun hit => ((h.mkdir _).mp hit).2 child
    have skip : m.name ∉ l.finalize := fun hit => no ((finish_iff old keys _).mp hit).1
    obtain ⟨packed, bind⟩ := h.cached m hm
    rw [hc] at bind
    rw [effect, ite_eq_right skip, install_member hp fs hm]
    exact OneDir.wrote hc bind _ h.once.2.1 child created (by simp [created, made, no, vacancy])
  by_cases reach : footprint p.write k
  · by_cases key : k ∈ keys
    · have mk := (h.mkdir k).mpr ⟨reach, child⟩
      have final : k ∈ l.finalize := (finish_iff old keys k).mpr ⟨mk, key⟩
      obtain ⟨m, hm, rfl, dir⟩ := (h.finalize k).mp final
      obtain ⟨packed, bind⟩ := h.cached m hm
      have mask : m.row.mode &&& 511 = m.row.mode % 512 := Nat.and_two_pow_sub_one_eq_mod _ 9
      rw [effect, ite_eq_left final, install_member hp fs hm]
      simp [metadata, bind, dir, pending _ mk, OneFile.step, Member.node, mask, privateDir]
    · have miss : (p.write.find? fun m => m.name == k) = none := by
        simpa [List.find?_eq_none, keys] using key
      simp [implicitDir _ reach key, install, reach, miss, privateDir]
  · have no : k ∉ l.mkdir := fun hit => reach ((h.mkdir _).mp hit).1
    have skip : k ∉ l.finalize := fun hit => no ((finish_iff old keys _).mp hit).1
    rw [effect, ite_eq_right skip, show written k = created k from OneDir.outside _ _ _ child]
    simp [install, reach, created, made, no]

theorem order (old : Cache) (keys : List String) :
    let l := phases old keys
    l.mkdir.Pairwise (fun x y => x ≤ y ∧ ¬x.startsWith (y ++ "/")) ∧
    l.finalize.Pairwise (fun x y => y ≤ x ∧ ¬y.startsWith (x ++ "/")) := by
  let l := phases old keys
  have sorted : l.mkdir.Pairwise (fun x y : String => decide (x ≤ y) = true) := by
    apply List.pairwise_mergeSort
    · simpa using (fun x y z : String => @Std.le_trans String _ _ x y z)
    · simpa using (fun x y : String => Std.le_total (a := x) (b := y))
  have ordered : l.mkdir.Pairwise (fun x y => x ≤ y ∧ ¬x.startsWith (y ++ "/")) := by
    apply sorted.imp
    intro x y h
    have le := of_decide_eq_true h
    refine ⟨le, ?_⟩
    intro bad
    obtain ⟨tail, eq⟩ := String.startsWith_string_iff.mp bad
    rw [String.toList_append, List.append_assoc] at eq
    have pref : y.toList <+: x.toList := ⟨_, eq⟩
    have same := Std.le_antisymm le (String.toList_le_toList_iff.mp pref.le)
    have lens := congrArg List.length eq
    simp [same] at lens
  exact ⟨ordered, List.pairwise_reverse.mpr (List.Pairwise.sublist List.filter_sublist ordered)⟩

theorem first_write_error {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top)
    {m : Member} {rest : Archive} {b : ByteArray}
    (first : ms.filter Member.isFile = m :: rest) (content : m.content = .file b) (n : Nat) :
    let l := phases old (ms.map Member.name)
    let result := run old fs reserved (ms.map Member.name) (.firstWriteError n)
    result m.name = some ⟨.file (b.extract 0 n), some 384, none⟩ ∧
    (∀ k ∈ l.mkdir, result k = some privateDir) ∧
    (∀ k, k ∉ l.mkdir → k ≠ m.name → result k = fs k) := by
  let l := phases old (ms.map Member.name)
  let created := l.mkdir.foldl mkdir fs
  have mem : m ∈ ms := (List.mem_filter.mp (show m ∈ ms.filter Member.isFile by simp [first])).1
  have files : l.files = m.name :: rest.map Member.name := by rw [h.files, first]; rfl
  have no : m.name ∉ l.mkdir := fun hit => ((h.mkdir _).mp hit).2 (by rw [files]; simp)
  have empty : fs m.name = none := fresh _ (List.any_eq_true.mpr ⟨m, mem, by simp⟩)
  obtain ⟨_, bind⟩ := h.cached m mem
  have cut : run old fs reserved (ms.map Member.name) (.firstWriteError n) =
      file old (.writeError n) created m.name := by
    simp only [run, free, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.files, first]
    rfl
  rw [cut]
  refine ⟨?_, ?_, ?_⟩
  · simp [file, bind, content, created, made, no, empty, OneFile.applyAt, OneFile.steps, OneFile.step]
  · intro k hk
    have ne : k ≠ m.name := fun eq => no (eq ▸ hk)
    rw [OneDir.off_file _ _ _ ne]
    change k ∈ l.mkdir at hk
    simp [created, made, hk, fresh k ((h.mkdir k).mp hk).1]
  · intro k hk ne
    rw [OneDir.off_file _ _ _ ne]
    change k ∉ l.mkdir at hk
    simp [created, made, hk]

end Silmaril.Proofs.Apps.Sqlar.Parents
