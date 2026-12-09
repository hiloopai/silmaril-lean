module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Module
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms

@[expose] public section

/-! # Readback of the metadata the writer derives: import grouping, `target_features`,
and the `name` section -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Successful encoder runs -/

theorem enc_bind_ok {α β : Type} {x : Binary.Enc α} {f : α → Binary.Enc β} {s s'' : Binary.Out} {b : β}
    (h : (x >>= f).run s = .ok (b, s'')) :
    ∃ a s', x.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') := by
  simp only [StateT.run_bind] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem enc_fail_ok {α : Type} {msg : String} {s s' : Binary.Out} {a : α}
    (h : (Binary.fail msg : Binary.Enc α).run s = .ok (a, s')) : False := by
  cases h

theorem enc_pure_ok {α : Type} {x a : α} {s s' : Binary.Out}
    (h : (pure x : Binary.Enc α).run s = .ok (a, s')) : x = a ∧ s = s' := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## Import grouping

`Split gs is es` is the shape of a successful `Binary.importEntries gs is` run: groups are
taken from the front of the import list, each of `n ≠ 0` imports that share a module (and,
for `byModuleAndDesc`, a description), and imports left once the groups run out are written
alone. Groups left once the imports run out are ignored. -/

theorem importGroup_ok {n : Nat} {is : List Import} {s s' : Binary.Out} {m : String} {grp : List Import}
    (h : (Binary.importGroup n is).run s = .ok ((m, grp), s')) :
    s' = s ∧ n ≠ 0 ∧ grp = is.take n ∧ grp.length = n ∧ ∀ i ∈ grp, i.module = m := by
  unfold Binary.importGroup at h
  simp only at h
  split at h
  · split at h
    · obtain ⟨e, rfl⟩ := enc_pure_ok h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rename_i c1 c2
      simp at c1 c2
      refine ⟨rfl, c1.1, rfl, by simp; omega, c2⟩
    · obtain ⟨_, _, hf, _⟩ := enc_bind_ok h; exact (enc_fail_ok hf).elim
  · obtain ⟨_, _, hf, _⟩ := enc_bind_ok h; exact (enc_fail_ok hf).elim

/-- The entry the writer writes for a `byModule` group: the shared-description encoding
when two or more imports share one description. -/
def byModuleEntry (m : String) (grp : List Import) : Binary.ImportEntry :=
  match grp with
  | i₀ :: _ :: _ =>
    if grp.all (·.desc == i₀.desc) then .byModuleAndDesc m i₀.desc (grp.map (·.name))
    else .byModule m (grp.map fun i => (i.name, i.desc))
  | _ => .byModule m (grp.map fun i => (i.name, i.desc))

/-- The splits `Binary.importEntries` makes. -/
inductive Split : List ImportGroup → List Import → List Binary.ImportEntry → Prop
  | nil (gs : List ImportGroup) : Split gs [] []
  | alone (i : Import) {is es} : Split [] is es → Split [] (i :: is) (.single i :: es)
  | single {gs} (i : Import) {is es} : Split gs is es → Split (.single :: gs) (i :: is) (.single i :: es)
  | byModule {n gs is es} (m : String) : is ≠ [] → n ≠ 0 → n ≤ is.length →
      (∀ i ∈ is.take n, i.module = m) → Split gs (is.drop n) es →
      Split (.byModule n :: gs) is (byModuleEntry m (is.take n) :: es)
  | byModuleAndDesc {n gs is es} (m : String) (d : ImportDesc) : is ≠ [] → n ≠ 0 → n ≤ is.length →
      (∀ i ∈ is.take n, i.module = m ∧ i.desc = d) → Split gs (is.drop n) es →
      Split (.byModuleAndDesc n :: gs) is (.byModuleAndDesc m d ((is.take n).map (·.name)) :: es)

theorem importEntries_split (gs : List ImportGroup) (is : List Import) :
    ∀ {s s' : Binary.Out} {es : List Binary.ImportEntry},
      (Binary.importEntries gs is).run s = .ok (es, s') → s' = s ∧ Split gs is es := by
  induction gs, is using Binary.importEntries.induct with
  | case1 gs =>
    intro s s' es h
    rw [Binary.importEntries.eq_def] at h
    obtain ⟨rfl, rfl⟩ := enc_pure_ok h
    exact ⟨rfl, .nil gs⟩
  | case2 i is ih =>
    intro s s' es h
    rw [Binary.importEntries.eq_def] at h
    obtain ⟨es', s1, h1, h⟩ := enc_bind_ok h
    obtain ⟨rfl, rfl⟩ := enc_pure_ok h
    obtain ⟨rfl, hs⟩ := ih h1
    exact ⟨rfl, .alone i hs⟩
  | case3 gs i is ih =>
    intro s s' es h
    rw [Binary.importEntries.eq_def] at h
    obtain ⟨es', s1, h1, h⟩ := enc_bind_ok h
    obtain ⟨rfl, rfl⟩ := enc_pure_ok h
    obtain ⟨rfl, hs⟩ := ih h1
    exact ⟨rfl, .single i hs⟩
  | case4 n gs is hne ih =>
    intro s s' es h
    rw [Binary.importEntries.eq_4 _ _ _ hne] at h
    obtain ⟨⟨m, grp⟩, s1, h1, h⟩ := enc_bind_ok h
    obtain ⟨e1, hn, rfl, hl, hm⟩ := importGroup_ok h1
    obtain ⟨es', s2, h2, h⟩ := enc_bind_ok h
    obtain ⟨e2, hs⟩ := ih h2
    have key : byModuleEntry m (is.take n) :: es' = es ∧ s2 = s' := by
      generalize is.take n = grp at h
      rcases grp with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact enc_pure_ok h
      · exact enc_pure_ok h
      · simp only [byModuleEntry] at h ⊢
        split at h <;> rename_i hc <;> simp only [hc] <;> exact enc_pure_ok h
    obtain ⟨rfl, rfl⟩ := key
    exact ⟨e2.trans e1, .byModule m hne hn (by simp at hl; omega) hm hs⟩
  | case5 n gs is hne ih =>
    intro s s' es h
    rw [Binary.importEntries.eq_5 _ _ _ hne] at h
    obtain ⟨⟨m, grp⟩, s1, h1, h⟩ := enc_bind_ok h
    obtain ⟨e1, hn, rfl, hl, hm⟩ := importGroup_ok h1
    simp only at h
    split at h
    · rename_i hd
      obtain ⟨es', s2, h2, h⟩ := enc_bind_ok h
      obtain ⟨e2, hs⟩ := ih h2
      obtain ⟨rfl, rfl⟩ := enc_pure_ok h
      refine ⟨e2.trans e1, .byModuleAndDesc m _ hne hn (by simp at hl; omega) (fun i hi => ⟨hm i hi, ?_⟩) hs⟩
      simpa using List.all_eq_true.mp hd i hi
    · obtain ⟨_, _, _, h⟩ := enc_bind_ok h
      obtain ⟨_, _, hf, _⟩ := enc_bind_ok h; exact (enc_fail_ok hf).elim

theorem entryImports_byModuleEntry {m : String} {grp : List Import} (h : ∀ i ∈ grp, i.module = m) :
    entryImports (byModuleEntry m grp) = grp := by
  have e1 : (grp.map fun i => (i.name, i.desc)).map (fun (p : String × ImportDesc) =>
      ({ module := m, name := p.1, desc := p.2 } : Import)) = grp := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id grp]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp, id, ← h i hi]
  rcases grp with _ | ⟨a, _ | ⟨b, t⟩⟩
  · rfl
  · simpa [byModuleEntry, entryImports] using e1
  · simp only [byModuleEntry]
    split
    · rename_i hd
      simp only [entryImports, List.map_map]
      conv => rhs; rw [← List.map_id (a :: b :: t)]
      refine List.map_congr_left fun i hi => ?_
      have := List.all_eq_true.mp hd i hi
      simp at this
      simp only [Function.comp, id, ← this, ← h i hi]
    · simpa [entryImports] using e1

theorem split_flatMap {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    (h : Split gs is es) : es.flatMap entryImports = is := by
  induction h with
  | nil => rfl
  | alone i _ ih => simp [entryImports, ih]
  | single i _ ih => simp [entryImports, ih]
  | byModule m _ _ _ hm _ ih =>
    simp only [List.flatMap_cons, entryImports_byModuleEntry hm, ih, List.take_append_drop]
  | @byModuleAndDesc n gs is es m d _ _ _ hm _ ih =>
    simp only [List.flatMap_cons, ih, entryImports, List.map_map]
    conv => rhs; rw [← List.take_append_drop n is]
    congr 1
    conv => rhs; rw [← List.map_id (is.take n)]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨h1, h2⟩ := hm i hi
    simp only [Function.comp, id, ← h1, ← h2]

theorem importGroup_byModuleEntry {m : String} {grp : List Import} :
    Norm.importGroup (byModuleEntry m grp) = .byModule grp.length := by
  rcases grp with _ | ⟨a, _ | ⟨b, t⟩⟩
  · rfl
  · rfl
  · simp only [byModuleEntry]
    split <;> simp [Norm.importGroup]

theorem split_groups_take {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    (h : Split gs is es) : ∃ k, es.map Norm.importGroup = Norm.groups is.length (gs.take k) := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | alone i _ ih =>
    obtain ⟨_, ih⟩ := ih
    refine ⟨0, ?_⟩
    simp only [List.take_nil] at ih
    simp [ih, Norm.groups, Norm.importGroup, List.replicate_succ]
  | single i _ ih =>
    obtain ⟨k, ih⟩ := ih
    refine ⟨k + 1, ?_⟩
    simp [ih, Norm.groups, Norm.importGroup]
  | @byModule n gs is es m _ _ hl _ _ ih =>
    obtain ⟨k, ih⟩ := ih
    refine ⟨k + 1, ?_⟩
    simp only [List.length_drop] at ih
    simp [ih, Norm.groups, importGroup_byModuleEntry, hl]
  | @byModuleAndDesc n gs is es m d _ _ hl _ _ ih =>
    obtain ⟨k, ih⟩ := ih
    refine ⟨k + 1, ?_⟩
    simp only [List.length_drop] at ih
    simp [ih, Norm.groups, Norm.importGroup, hl]

theorem split_groups {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    (h : Split gs is es) (hpos : ∀ g ∈ gs, groupSize g ≠ 0) (hcov : (gs.map groupSize).sum ≤ is.length) :
    es.map Norm.importGroup = Norm.groups is.length gs := by
  induction h with
  | nil gs =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      have := hpos g (by simp)
      simp at hcov; omega
  | alone i _ ih =>
    simp [ih (by simp) (by simp), Norm.groups, Norm.importGroup, List.replicate_succ]
  | single i _ ih =>
    simp [groupSize] at hcov
    simp [ih (fun g hg => hpos g (by simp [hg])) (by omega), Norm.groups,
      Norm.importGroup]
  | @byModule n gs is es m _ _ hl _ _ ih =>
    simp [groupSize] at hcov
    have := ih (fun g hg => hpos g (by simp [hg])) (by simp; omega)
    simp only [List.length_drop] at this
    simp [this, Norm.groups, importGroup_byModuleEntry, hl]
  | @byModuleAndDesc n gs is es m d _ _ hl _ _ ih =>
    simp [groupSize] at hcov
    have := ih (fun g hg => hpos g (by simp [hg])) (by simp; omega)
    simp only [List.length_drop] at this
    simp [this, Norm.groups, Norm.importGroup, hl]

theorem fits_byModuleEntry {m : String} {grp : List Import} (hne : grp ≠ [])
    (hl : grp.length < 2 ^ 32) (hm : ∀ i ∈ grp, i.module = m) (hf : ∀ i ∈ grp, ImportFits i) :
    Fits.importEntry (byModuleEntry m grp) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hma : m.utf8ByteSize < 2 ^ 32 := by
    rw [← hm a (by simp)]; exact (hf a (by simp)).1
  have hitems : ∀ p ∈ (a :: t).map (fun i => (i.name, i.desc)),
      p.1.utf8ByteSize < 2 ^ 32 ∧ Fits.importDesc p.2 := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact ⟨(hf i hi).2.1, (hf i hi).2.2⟩
  rcases t with _ | ⟨b, t⟩
  · exact ⟨hma, by simp, by simp, hitems, by simp⟩
  · simp only [byModuleEntry]
    split
    · refine ⟨hma, by simp, by simpa using hl, (hf a (by simp)).2.2, ?_⟩
      intro n hn
      simp only [List.mem_map] at hn
      obtain ⟨i, hi, rfl⟩ := hn
      exact (hf i hi).2.1
    · rename_i hd
      refine ⟨hma, by simp, by simpa using hl, hitems, fun _ => ?_⟩
      simpa using hd

theorem split_fits {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    (h : Split gs is es) (hl : is.length < 2 ^ 32) (hf : ∀ i ∈ is, ImportFits i) :
    ∀ e ∈ es, Fits.importEntry e := by
  induction h with
  | nil => simp
  | alone i _ ih | single i _ ih =>
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact hf i (by simp)
    · exact ih (by simp at hl; omega) (fun j hj => hf j (by simp [hj])) e he
  | @byModule n gs is es m hne hn hle hm _ ih =>
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · refine fits_byModuleEntry (by simpa [List.take_eq_nil_iff] using ⟨hn, hne⟩)
        (by simp; omega) hm fun i hi => hf i (List.mem_of_mem_take hi)
    · exact ih (by simp; omega) (fun j hj => hf j (List.mem_of_mem_drop hj)) e he
  | @byModuleAndDesc n gs is es m d hne hn hle hm _ ih =>
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · obtain ⟨a, t, ha⟩ := List.exists_cons_of_ne_nil
        (show is.take n ≠ [] by simpa [List.take_eq_nil_iff] using ⟨hn, hne⟩)
      have hai : a ∈ is := List.mem_of_mem_take (ha ▸ List.mem_cons_self)
      obtain ⟨hma, hda⟩ := hm a (ha ▸ List.mem_cons_self)
      refine ⟨hma ▸ (hf a hai).1, by simp [ha], by simp; omega, hda ▸ (hf a hai).2.2, ?_⟩
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (hf i (List.mem_of_mem_take hi)).2.1
    · exact ih (by simp; omega) (fun j hj => hf j (List.mem_of_mem_drop hj)) e he

theorem split_length {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    (h : Split gs is es) : es.length ≤ is.length := by
  induction h with
  | nil => simp
  | alone _ _ ih | single _ _ ih => simp; omega
  | byModule _ hne hn hle _ _ ih | byModuleAndDesc _ _ hne hn hle _ _ ih => simp at ih ⊢; omega

/-! ### The writer's import entries -/

/-- `importEntries` only checks: it leaves the writer state alone. -/
theorem importEntries_state {gs : List ImportGroup} {is : List Import}
    {es : List Binary.ImportEntry} {s s' : Binary.Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s')) : s' = s :=
  (importEntries_split gs is h).1

/-- The written entries flatten back to the import list. -/
theorem importEntries_flatMap {gs : List ImportGroup} {is : List Import}
    {es : List Binary.ImportEntry} {s s' : Binary.Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s')) : es.flatMap entryImports = is :=
  split_flatMap (importEntries_split gs is h).2

/-- The decoder's groups of the written entries are `Norm.groups` of the groups the writer
used: a prefix of `gs` (those left once the imports run out are dropped). -/
theorem importEntries_groups_take {gs : List ImportGroup} {is : List Import}
    {es : List Binary.ImportEntry} {s s' : Binary.Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s')) :
    ∃ k, es.map Norm.importGroup = Norm.groups is.length (gs.take k) :=
  split_groups_take (importEntries_split gs is h).2

/-- When the groups are nonempty and cover at most the import list, the decoder's groups of
the written entries are `Norm.groups is.length gs`. -/
theorem importEntries_groups {gs : List ImportGroup} {is : List Import}
    {es : List Binary.ImportEntry} {s s' : Binary.Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hpos : ∀ g ∈ gs, groupSize g ≠ 0) (hcov : (gs.map groupSize).sum ≤ is.length) :
    es.map Norm.importGroup = Norm.groups is.length gs :=
  split_groups (importEntries_split gs is h).2 hpos hcov

/-- The same, through `Norm.encoding`: its import groups are the decoder's groups after the
"all single ↦ `[]`" step. -/
theorem importEntries_encoding {gs : List ImportGroup} {is : List Import}
    {es : List Binary.ImportEntry} {s s' : Binary.Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hpos : ∀ g ∈ gs, groupSize g ≠ 0) (hcov : (gs.map groupSize).sum ≤ is.length)
    (labels : Bool) :
    (Norm.encoding is.length { importGroups := gs, labelNames := labels }).importGroups =
      if (es.map Norm.importGroup).all (· == .single) then [] else es.map Norm.importGroup := by
  simp only [Norm.encoding, importEntries_groups h hpos hcov]

/-- Every written entry satisfies `Fits.importEntry`, given per-import bounds. -/
theorem importEntries_fits {gs : List ImportGroup} {is : List Import}
    {es : List Binary.ImportEntry} {s s' : Binary.Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hl : is.length < 2 ^ 32) (hf : ∀ i ∈ is, ImportFits i) : ∀ e ∈ es, Fits.importEntry e :=
  split_fits (importEntries_split gs is h).2 hl hf

/-! ### The decoder's import section -/

theorem rest_toArray (bs : List UInt8) : ({ bytes := ⟨bs.toArray⟩ } : Cursor).rest = bs ++ [] := by
  simp [Cursor.rest]

theorem reads_runPayload {α : Type} {d : Dec α} {bs : List UInt8} {a : α} (h : Reads d bs a)
    (id base : Nat) : runPayload d id base ⟨bs.toArray⟩ = .ok a := by
  have := h { bytes := ⟨bs.toArray⟩ } [] (by simp) (rest_toArray bs)
  simp [runPayload, this, ByteArray.size]

/-- The writer's import section is read back: the decoder's entries give the imports back,
and the groups `es.map Norm.importGroup`, without normalizations or outside findings. -/
theorem rb_importEntries {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    {s s' : Binary.Out} (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hl : is.length < 2 ^ 32) (hf : ∀ i ∈ is, ImportFits i) :
    ∃ bs, Emits (Binary.vec Binary.importEntry es) bs ∧
      Reads (vec importEntry "import") bs
        (es.map fun e => (some (entryImports e, Norm.importGroup e), [], [])) := by
  obtain ⟨_, hs⟩ := importEntries_split gs is h
  exact rb_importSection es (Nat.lt_of_le_of_lt (split_length hs) hl) (split_fits hs hl hf)

theorem known_imports {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    {s s' : Binary.Out} (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hl : is.length < 2 ^ 32) (hf : ∀ i ∈ is, ImportFits i) :
    ∃ bs, Emits (Binary.vec Binary.importEntry es) bs ∧
      ∀ (a : Acc) (off poff : Nat), a.lastRank.any (· ≥ 1) = false →
        ∃ a', a.known ⟨2, off, poff, bs⟩ = .ok a' ∧ a'.m = { a.m with imports := is } ∧
          a'.groups = (if (es.map Norm.importGroup).all (· == .single) then []
            else es.map Norm.importGroup) := by
  obtain ⟨_, hs⟩ := importEntries_split gs is h
  obtain ⟨bs, he, hr⟩ := rb_importEntries h hl hf
  refine ⟨bs, he, fun a off poff ha => ?_⟩
  have hp := reads_runPayload hr 2 poff
  refine ⟨?w, ?h1, ?h2, ?h3⟩
  case h1 =>
    simp only [Acc.known, sectionRank, hp, pure_bind, ha, Bool.false_eq_true, ↓reduceIte]
    exact rfl
  case h2 =>
    split_ifs <;> simp [List.flatMap_map, split_flatMap hs]
  case h3 =>
    split_ifs <;> simp_all [List.filterMap_map, Function.comp_def]

/-! ## `target_features` -/

theorem rb_targetFeatures (fs : List (UInt8 × String)) (hl : fs.length < 2 ^ 32)
    (h : ∀ p ∈ fs, p.2.utf8ByteSize < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (fun (p, n) => do Binary.bytes [p]; Binary.name n) fs) bs ∧
      Reads (vec (do
        let b ← readByte "feature prefix"
        return (b.toUInt8, ← name)) "feature") bs fs := by
  have := rb_vec (fun (p, n) => do Binary.bytes [p]; Binary.name n) (do
        let b ← readByte "feature prefix"
        return (b.toUInt8, ← name)) id fs "feature" hl fun x hx => by
    obtain ⟨bn, en, rn⟩ := rb_name _ (h x hx)
    refine ⟨x.1 :: bn, ?_, ?_⟩
    · simpa using emits_seq (emits_bytes [x.1]) en
    · refine reads_bind (b₁ := [x.1]) (b₂ := bn) (reads_readByte _ x.1) ?_
      simpa using reads_map_eq (g := Prod.mk x.1) rn rfl
  simpa using this

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a :=
  rfl

/-- The decoder's `target_features` step on a payload the reader takes back. -/
theorem custom_targetFeatures (a : Acc) (k : Nat) (s : RawSection) {base : Nat}
    {bs : List UInt8} {fs : List (UInt8 × String)}
    (hn : customName s = .ok ("target_features", base, ⟨bs.toArray⟩))
    (hr : Reads (vec (do
        let b ← readByte "feature prefix"
        return (b.toUInt8, ← name)) "feature") bs fs) :
    a.custom k s = .ok { a with
      targetFeatures := a.targetFeatures ++ fs
      targetFeaturesRead := true
      normalized := a.normalized ++
        (if a.targetFeaturesRead then [Normalized.targetFeaturesMerged s.offset] else []) } := by
  have e₁ : ("target_features" == "name") = false := by decide
  have e₂ : ("target_features" == "target_features") = true := by decide
  simp only [Acc.custom, hn, except_ok_bind, e₁, e₂, reads_runPayload hr, Bool.false_eq_true,
    ↓reduceIte]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

/-! ## The `name` section

The writer's payload is a sequence of framed subsections (`nameItems`), one per nonempty
map, in increasing id order. The repository's reader (`Binary.Names.readNameData`, on the
Core decoder's `DecodeM`) reads each back (`readSubsections_frames`), and the kept
subsections give `Norm.names` (`nameItems_names`). Every bound the reader needs (`u32`
indices, name sizes and lengths, strictly increasing indices, `u32` subsection sizes) is
one the writer checks, so the law needs only that the writer succeeds. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NamePayload

open Silmaril.Wasm.Binary (Bytes U32 Name Vec Seq Byte Utf8)
open Silmaril.Wasm.Binary.Names
open Silmaril.Wasm.Binary.Core.Decode (DecodeM ReadsBack Complete readU readVec readName readBytes
  readByte remaining extractForKernel)
open Silmaril.Wasm.Wax.Full.Binary (uleb)

abbrev CCursor := Silmaril.Wasm.Binary.Core.Decode.Cursor

theorem crest_advance {c : CCursor} {bs rest : Bytes} (h : c.rest = bs ++ rest) :
    ({ c with pos := c.pos + bs.length } : CCursor).rest = rest := by
  simp only [Silmaril.Wasm.Binary.Core.Decode.Cursor.rest] at h ⊢
  rw [← List.drop_drop, h, List.drop_left]

theorem cpos_advance {c : CCursor} {bs rest : Bytes} (hc : c.pos ≤ c.bytes.size)
    (h : c.rest = bs ++ rest) : c.pos + bs.length ≤ c.bytes.size := by
  have := congrArg List.length h
  simp only [Silmaril.Wasm.Binary.Core.Decode.Cursor.rest, List.length_drop, Array.length_toList,
    ByteArray.size_data, List.length_append] at this
  omega

theorem rbc_pure {α : Type} (a : α) : ReadsBack (pure a : DecodeM α) [] a := by
  intro c rest _ _
  rfl

theorem rbc_bind {α β : Type} {p : DecodeM α} {f : α → DecodeM β} {bs bs' : Bytes}
    {a : α} {b : β} (hp : ReadsBack p bs a) (hf : ReadsBack (f a) bs' b) :
    ReadsBack (p >>= f) (bs ++ bs') b := by
  intro c rest hc h
  rw [List.append_assoc] at h
  rw [StateT.run_bind, hp hc h]
  change (f a).run _ = _
  rw [hf (cpos_advance hc h) (crest_advance h)]
  simp only [List.length_append, Nat.add_assoc]

theorem rbc_bind_nil {α β : Type} {p : DecodeM α} {f : α → DecodeM β} {bs : Bytes}
    {a : α} {b : β} (hp : ReadsBack p bs a) (hf : ReadsBack (f a) [] b) :
    ReadsBack (p >>= f) bs b := by
  simpa using rbc_bind hp hf

/-! ### Name maps -/

/-- The bytes `Binary.name` writes. -/
def nameBytes (s : String) : List UInt8 := uleb s.toUTF8.size ++ s.toUTF8.data.toList

theorem name_nameBytes {s : String} (h : s.utf8ByteSize < 2 ^ 32) : Name (nameBytes s) s := by
  have hs : s.toUTF8.size < 2 ^ 32 := by simpa using h
  refine Name.mk (Vec.mk ?_ ?_) (Silmaril.Wasm.Binary.Utf8.toUTF8 s)
  · simpa using Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hs
  · generalize s.toUTF8.data.toList = l
    induction l with
    | nil => exact Seq.nil
    | cons b l ih => exact Seq.cons (b := [b]) (Byte.mk b) ih

/-- The bytes of a name map's entries. -/
def assocBytes (p : Nat × String) : List UInt8 := uleb p.1 ++ nameBytes p.2

def mapBytes (l : List (Nat × String)) : List UInt8 := uleb l.length ++ l.flatMap assocBytes

theorem seq_flatMap {α : Type} {G : Bytes → α → Prop} (f : α → Bytes) :
    ∀ l : List α, (∀ x ∈ l, G (f x) x) → Seq G (l.flatMap f) l
  | [], _ => Seq.nil
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact Seq.cons (h x (by simp)) (seq_flatMap f l fun y hy => h y (by simp [hy]))

theorem readNameAssoc_complete : Complete NameAssoc readNameAssoc := by
  intro bs a h
  cases h with
  | mk hi hn =>
    unfold readNameAssoc
    exact rbc_bind (Silmaril.Wasm.Binary.Core.Decode.readU_complete (by decide) hi)
      (rbc_bind_nil (Silmaril.Wasm.Binary.Core.Decode.readName_complete hn) (rbc_pure _))

theorem un_ne_nil {N : Nat} {b : Bytes} {n : Nat} (h : Silmaril.Wasm.Binary.UN N b n) : b ≠ [] := by
  cases h <;> simp

theorem nameAssoc_ne_nil {b : Bytes} {a : Nat × String} (h : NameAssoc b a) : b ≠ [] := by
  cases h with
  | mk hi _ => simp [un_ne_nil hi]

/-- A name map the reader takes: a `u32` length, `u32` indices, names with `u32` sizes,
strictly increasing indices. -/
def MapOK (l : List (Nat × String)) : Prop :=
  l.length < 2 ^ 32 ∧ (∀ p ∈ l, p.1 < 2 ^ 32 ∧ p.2.utf8ByteSize < 2 ^ 32) ∧
    StrictlyIncreasing (l.map Prod.fst) = true

theorem nameMapG_mapBytes {l : List (Nat × String)} (h : MapOK l) : NameMapG (mapBytes l) l :=
  ⟨Vec.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 h.1) (seq_flatMap assocBytes l fun p hp =>
      NameAssoc.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 (h.2.1 p hp).1)
        (name_nameBytes (h.2.1 p hp).2)), h.2.2⟩

theorem readNameMap_complete : Complete NameMapG readNameMap := by
  intro bs l ⟨hv, hs⟩
  unfold readNameMap
  refine rbc_bind_nil (Silmaril.Wasm.Binary.Core.Decode.readVec_complete readNameAssoc_complete
    nameAssoc_ne_nil hv) ?_
  simp only [hs, ↓reduceIte]
  exact rbc_pure l

theorem readIndirectAssoc_complete : Complete IndirectAssoc readIndirectAssoc := by
  intro bs a h
  cases h with
  | mk hi hm =>
    unfold readIndirectAssoc
    exact rbc_bind (Silmaril.Wasm.Binary.Core.Decode.readU_complete (by decide) hi)
      (rbc_bind_nil (readNameMap_complete hm) (rbc_pure _))

theorem indirectAssoc_ne_nil {b : Bytes} {a : Nat × NameMap} (h : IndirectAssoc b a) : b ≠ [] := by
  cases h with
  | mk hi _ => simp [un_ne_nil hi]

/-- The bytes of an indirect name map. -/
def indBytes (l : List (Nat × List (Nat × String))) : List UInt8 :=
  uleb l.length ++ l.flatMap fun p => uleb p.1 ++ mapBytes p.2

/-- An indirect name map the reader takes. -/
def IndOK (l : List (Nat × List (Nat × String))) : Prop :=
  l.length < 2 ^ 32 ∧ (∀ p ∈ l, p.1 < 2 ^ 32 ∧ MapOK p.2) ∧
    StrictlyIncreasing (l.map Prod.fst) = true

theorem readIndirectNameMap_readsBack {l : List (Nat × List (Nat × String))} (h : IndOK l) :
    ReadsBack readIndirectNameMap (indBytes l) l := by
  have hv : Vec IndirectAssoc (indBytes l) l :=
    Vec.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 h.1) (seq_flatMap (fun p => uleb p.1 ++ mapBytes p.2)
      l fun p hp => IndirectAssoc.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 (h.2.1 p hp).1)
        (nameMapG_mapBytes (h.2.1 p hp).2))
  unfold readIndirectNameMap
  refine rbc_bind_nil (Silmaril.Wasm.Binary.Core.Decode.readVec_complete readIndirectAssoc_complete
    indirectAssoc_ne_nil hv) ?_
  simp only [h.2.2, ↓reduceIte]
  exact rbc_pure l

theorem readContent_name {s : String} (h : s.utf8ByteSize < 2 ^ 32) :
    ReadsBack (readContent .name) (nameBytes s) (.name s) :=
  rbc_bind_nil (Silmaril.Wasm.Binary.Core.Decode.readName_complete (name_nameBytes h)) (rbc_pure _)

theorem readContent_map {l : List (Nat × String)} (h : MapOK l) :
    ReadsBack (readContent .map) (mapBytes l) (.map l) :=
  rbc_bind_nil (readNameMap_complete (nameMapG_mapBytes h)) (rbc_pure _)

theorem readContent_indirect {l : List (Nat × List (Nat × String))} (h : IndOK l) :
    ReadsBack (readContent .indirect) (indBytes l) (.indirect l) :=
  rbc_bind_nil (readIndirectNameMap_readsBack h) (rbc_pure _)

/-! ### Framed subsections -/

/-- A subsection: its id, its contents' bytes, and what they read as. -/
abbrev Item := Nat × List UInt8 × Content

def frame (a : Item) : List UInt8 := a.1.toUInt8 :: (uleb a.2.1.length ++ a.2.1)

def frames (items : List Item) : List UInt8 := items.flatMap frame

/-- What the reader needs of a subsection. -/
def Good (a : Item) : Prop :=
  a.1 < 256 ∧ shapeOf? a.1 = some a.2.2.shape ∧ a.2.1.length < 2 ^ 32 ∧
    ReadsBack (readContent a.2.2.shape) a.2.1 a.2.2

/-- Ids strictly increasing, from `k` on. -/
def IdsAbove : Nat → List Item → Prop
  | _, [] => True
  | k, a :: t => k ≤ a.1 ∧ IdsAbove (a.1 + 1) t

theorem remaining_run (c : CCursor) : remaining.run c = .ok (c.bytes.size - c.pos, c) := rfl

theorem readBytes_readsBack (bs : Bytes) :
    ReadsBack (readBytes bs.length) bs bs.toByteArray := by
  intro c rest hc h
  have fits := cpos_advance hc h
  simp only [readBytes, StateT.run_bind, StateT.run_get, pure_bind, fits, ↓reduceIte,
    StateT.run_set, StateT.run_pure]
  have eq : extractForKernel c.bytes c.pos (c.pos + bs.length) = bs.toByteArray := by
    apply ByteArray.ext (Array.ext' ?_)
    simp only [extractForKernel, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    rw [show c.bytes.data.toList.drop c.pos = bs ++ rest from h, List.take_left]
    simp
  rw [eq]
  rfl

theorem parseExact_of_readsBack {α : Type} {p : DecodeM α} {bs : Bytes} {a : α}
    (h : ReadsBack p bs a) : parseExact p bs.toByteArray = .ok a := by
  have := @h ⟨bs.toByteArray, 0⟩ [] (by simp) (by
    simp [Silmaril.Wasm.Binary.Core.Decode.Cursor.rest, List.data_toByteArray])
  simp [parseExact, this]

theorem step_good {st : ReadState} {off : Nat} {a : Item} (ha : Good a) (hk : st.next ≤ a.1) :
    st.step off a.1 a.2.1.toByteArray =
      { next := a.1 + 1, entries := st.entries ++ [(a.1, a.2.2)], issues := st.issues } := by
  obtain ⟨_, hs, _, hr⟩ := ha
  simp [ReadState.step, hs, parseExact_of_readsBack hr, show ¬ a.1 < st.next by omega]

theorem readSubsections_frames : ∀ (items : List Item) (fuel : Nat) (st : ReadState) (c : CCursor),
    items.length ≤ fuel → IdsAbove st.next items → (∀ a ∈ items, Good a) →
    c.pos ≤ c.bytes.size → c.rest = frames items →
    ∃ nx, (readSubsections fuel st).run c =
      .ok ({ next := nx, entries := st.entries ++ items.map (fun a => (a.1, a.2.2)),
             issues := st.issues }, { c with pos := c.pos + (frames items).length })
  | [], fuel, st, c, _, _, _, hp, hc => by
    refine ⟨st.next, ?_⟩
    have h0 : c.bytes.size - c.pos = 0 := by
      have := congrArg List.length hc
      simp [Silmaril.Wasm.Binary.Core.Decode.Cursor.rest, frames] at this
      omega
    cases fuel with
    | zero => simp [readSubsections, frames]; rfl
    | succ f =>
      simp only [readSubsections, StateT.run_bind, remaining_run, h0]
      simp [frames]; rfl
  | a :: t, fuel, st, c, hl, hids, hg, hp, hc => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    obtain ⟨ha256, _, hlen, _⟩ := hg a (by simp)
    obtain ⟨hk, hids'⟩ := hids
    have hc' : c.rest = [a.1.toUInt8] ++ (uleb a.2.1.length ++ (a.2.1 ++ frames t)) := by
      rw [hc]; simp [frames, frame]
    have h1 := Silmaril.Wasm.Binary.Core.Decode.readByte_complete (Byte.mk a.1.toUInt8) hp hc'
    have hp1 := cpos_advance hp hc'
    have hc1 := crest_advance hc'
    have h2 := Silmaril.Wasm.Binary.Core.Decode.readU_complete (by decide)
      (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hlen) hp1 hc1
    have hne : c.bytes.size - c.pos ≠ 0 := by
      have := congrArg List.length hc'
      simp [Silmaril.Wasm.Binary.Core.Decode.Cursor.rest] at this
      omega
    simp only [readSubsections, StateT.run_bind, remaining_run]
    have okb : ∀ {ε α β : Type} (x : α) (g : α → Except ε β), (Except.ok x >>= g) = g x :=
      fun _ _ => rfl
    have hp2 := cpos_advance hp1 hc1
    have hc2 := crest_advance hc1
    have h3 := readBytes_readsBack a.2.1 hp2 hc2
    have hp3 := cpos_advance hp2 hc2
    have hc3 := crest_advance hc2
    have hs := step_good (off := c.pos) (hg a (by simp)) hk
    obtain ⟨nx, ih⟩ := readSubsections_frames t f (st.step c.pos a.1 a.2.1.toByteArray) _
      (by simp at hl; omega) (by rw [hs]; exact hids') (fun b hb => hg b (by simp [hb])) hp3
      (by simpa using hc3)
    refine ⟨nx, ?_⟩
    simp only [beq_iff_eq, hne, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, h1, okb]
    simp only [h2, okb]
    simp only [h3, okb]
    have e : (a.1.toUInt8).toNat = a.1 := by simp; omega
    simp only [List.length_singleton] at ih ⊢
    rw [e, ih, hs]
    simp [frames, frame, Nat.add_assoc]
    omega

theorem frames_length_ge (items : List Item) : items.length ≤ (frames items).length := by
  induction items with
  | nil => simp [frames]
  | cons a t ih => simp [frames, frame] at ih ⊢; omega

theorem readNameData_frames (items : List Item) (hg : ∀ a ∈ items, Good a) (hids : IdsAbove 0 items) :
    readNameData (frames items).toByteArray =
      .ok { entries := items.map (fun a => (a.1, a.2.2)), issues := [] } := by
  obtain ⟨nx, h⟩ := readSubsections_frames items (frames items).toByteArray.size {}
    ⟨(frames items).toByteArray, 0⟩ (by simpa using frames_length_ge items) hids hg (by simp)
    (by simp [Silmaril.Wasm.Binary.Core.Decode.Cursor.rest, List.data_toByteArray])
  simp only [List.size_toByteArray] at h
  simp [readNameData, h]

/-! ### The writer -/

open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)
open Silmaril.Wasm.Wax.Full.Binary (Enc Out)
open Silmaril.Wasm.Wax.Full
open Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
  (emits_u32 emits_bytes emits_byte byteArray_toList)

/-! ### Successful writer runs append bytes -/

/-- A successful run of `e` appends `bs`, under the side condition `P`. -/
def Wrote (e : Enc Unit) (bs : List UInt8) (P : Prop) : Prop :=
  ∀ s s' u, e.run s = .ok (u, s') → P ∧ s'.bytes = s.bytes ++ bs.toArray

theorem wrote_of_emits {e : Enc Unit} {bs : List UInt8} (h : Emits e bs) : Wrote e bs True := by
  intro s s' u hr
  rw [h s] at hr
  cases hr
  exact ⟨trivial, rfl⟩

theorem wrote_bind {e₁ e₂ : Enc Unit} {b₁ b₂ : List UInt8} {P Q : Prop}
    (h₁ : Wrote e₁ b₁ P) (h₂ : Wrote e₂ b₂ Q) : Wrote (e₁ >>= fun _ => e₂) (b₁ ++ b₂) (P ∧ Q) := by
  intro s s' u hr
  obtain ⟨u₁, s₁, r₁, r₂⟩ := enc_bind_ok hr
  obtain ⟨p, e₁⟩ := h₁ s s₁ u₁ r₁
  obtain ⟨q, e₂⟩ := h₂ s₁ s' u r₂
  refine ⟨⟨p, q⟩, ?_⟩
  rw [e₂, e₁]; simp

theorem wrote_mono {e : Enc Unit} {bs : List UInt8} {P Q : Prop} (h : Wrote e bs P) (hpq : P → Q) :
    Wrote e bs Q := fun s s' u hr => (h s s' u hr).imp_left hpq

theorem wrote_u32 (n : Nat) (w : String) : Wrote (Binary.u32 n w) (uleb n) (n < 2 ^ 32) := by
  intro s s' u hr
  by_cases hn : n < 2 ^ 32
  · exact ⟨hn, (wrote_of_emits (emits_u32 w hn) s s' u hr).2⟩
  · simp only [Binary.u32, Binary.u32?, hn, ↓reduceIte] at hr
    exact (enc_fail_ok hr).elim


theorem wrote_name (s : String) : Wrote (Binary.name s) (nameBytes s) (s.utf8ByteSize < 2 ^ 32) := by
  have := wrote_bind (wrote_u32 s.toUTF8.size "name length") (wrote_of_emits (emits_bytes s.toUTF8.toList))
  unfold nameBytes
  rw [← byteArray_toList]
  exact wrote_mono this fun (h : _ ∧ True) => by simpa using h.1

theorem wrote_forM {α : Type} (f : α → Enc Unit) (g : α → List UInt8) (P : α → Prop)
    (h : ∀ x, Wrote (f x) (g x) (P x)) :
    ∀ l : List α, Wrote (l.forM f) (l.flatMap g) (∀ x ∈ l, P x)
  | [] => by
    intro s s' u hr
    cases hr
    exact ⟨by simp, by simp⟩
  | x :: l => by
    have := wrote_bind (h x) (wrote_forM f g P h l)
    simp only [List.flatMap_cons]
    exact wrote_mono this fun ⟨p, q⟩ y hy => by
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact p
      · exact q y hy

theorem wrote_vec {α : Type} (f : α → Enc Unit) (g : α → List UInt8) (P : α → Prop)
    (h : ∀ x, Wrote (f x) (g x) (P x)) (l : List α) :
    Wrote (Binary.vec f l) (uleb l.length ++ l.flatMap g) (l.length < 2 ^ 32 ∧ ∀ x ∈ l, P x) :=
  wrote_bind (wrote_u32 _ _) (wrote_forM f g P h l)


/-! ### The `name` section writer -/

open Silmaril.Wasm.Wax.Full.Binary.Decode (sortByIdx)

theorem dup_sorted {α : Type} :
    ∀ l : List (Nat × α), l.Pairwise (fun a b => a.1 ≤ b.1) →
      Binary.sortedNames.dup l = false → StrictlyIncreasing (l.map Prod.fst) = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: r, hp, hd => by
    simp only [Binary.sortedNames.dup, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hd
    have hab : a.1 ≤ b.1 := List.rel_of_pairwise_cons hp (by simp)
    have := dup_sorted (b :: r) (List.Pairwise.of_cons hp) hd.2
    simp only [List.map_cons, StrictlyIncreasing] at this ⊢
    rw [this]
    simp; omega

theorem sortedNames_ok {α : Type} {l : List (Nat × α)} {r : List (Nat × α)} {s s' : Out}
    (h : (Binary.sortedNames l).run s = .ok (r, s')) :
    r = sortByIdx l ∧ s' = s ∧ StrictlyIncreasing (r.map Prod.fst) = true := by
  unfold Binary.sortedNames at h
  simp only at h
  split at h
  · exact (enc_fail_ok h).elim
  · rename_i hd
    obtain ⟨rfl, rfl⟩ := enc_pure_ok h
    refine ⟨rfl, rfl, dup_sorted _ ?_ (by simpa using hd)⟩
    exact List.Pairwise.imp (fun h => of_decide_eq_true h)
      (List.pairwise_mergeSort (le := fun a b => decide (a.1 ≤ b.1))
        (fun a b c h₁ h₂ => by simp at *; omega) (fun a b => by simp; omega) l)

theorem sub_ok {e : Enc Unit} {o : Out} {s s' : Out} (h : (Binary.sub e).run s = .ok (o, s')) :
    s' = s ∧ ∃ u, e.run {} = .ok (u, o) := by
  unfold Binary.sub at h
  cases hr : e.run {} with
  | error err =>
    simp only [Binary.run, hr] at h
    exact (enc_fail_ok h).elim
  | ok p =>
    simp only [Binary.run, hr] at h
    obtain ⟨rfl, rfl⟩ := enc_pure_ok h
    exact ⟨rfl, p.1, rfl⟩


/-- An indirect name map as the writer sorts it: by outer index, each inner map by index. -/
def sortIndirect (l : List (Nat × List (Nat × String))) : List (Nat × List (Nat × String)) :=
  (sortByIdx l).map fun p => (p.1, sortByIdx p.2)

/-- The subsection the writer writes for a name map (none when the map is empty). -/
def mapItems (k : Nat) (l : List (Nat × String)) : List Item :=
  if l.isEmpty then [] else [(k, mapBytes (sortByIdx l), .map (sortByIdx l))]

/-- The subsection the writer writes for an indirect name map. -/
def indItems (k : Nat) (l : List (Nat × List (Nat × String))) : List Item :=
  if l.isEmpty then [] else [(k, indBytes (sortIndirect l), .indirect (sortIndirect l))]

theorem bytes_of_wrote {o : Out} {bs : List UInt8} (h : o.bytes = (({} : Out).bytes) ++ bs.toArray) :
    o.bytes.size = bs.length ∧ o.bytes.toList = bs := by
  rw [h]; simp

theorem wrote_frame (k : Nat) (o : Out) :
    Wrote (do Binary.byte k; Binary.u32 o.bytes.size "subsection size"; Binary.bytes o.bytes.toList)
      ([k.toUInt8] ++ (uleb o.bytes.size ++ o.bytes.toList)) (o.bytes.size < 2 ^ 32) :=
  wrote_mono (wrote_bind (wrote_of_emits (emits_byte k))
    (wrote_bind (wrote_u32 o.bytes.size "subsection size") (wrote_of_emits (emits_bytes _))))
    fun h => h.2.1

theorem wrote_nameSubsection {k : Nat} (hk : k < 256) (hs : shapeOf? k = some .map)
    (l : List (Nat × String)) :
    Wrote (Binary.nameSubsection k l) (frames (mapItems k l)) (∀ a ∈ mapItems k l, Good a) := by
  intro s s' u h
  unfold Binary.nameSubsection at h
  cases hl : l.isEmpty
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, s1, h1, hrest⟩ := enc_bind_ok h
    clear h
    obtain ⟨rfl, rfl, hsi⟩ := sortedNames_ok h1
    obtain ⟨o, s2, h2, h3⟩ := enc_bind_ok hrest
    obtain ⟨rfl, u', ho⟩ := sub_ok h2
    obtain ⟨⟨hlen, hent⟩, hob⟩ := wrote_vec _ assocBytes _
      (fun x => wrote_bind (wrote_u32 x.1 _) (wrote_name x.2)) _ {} o u' ho
    obtain ⟨hsz, hb⟩ := wrote_frame k o _ s' u h3
    obtain ⟨e1, e2⟩ := bytes_of_wrote hob
    simp only [mapItems, hl, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, forall_eq]
    rw [e1] at hsz
    refine ⟨⟨hk, hs, hsz, readContent_map ⟨hlen, fun p hp => hent p hp, hsi⟩⟩, ?_⟩
    rw [hb, e1, e2]
    simp [frames, frame, mapBytes]
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := enc_pure_ok h
    simp [mapItems, hl, frames]


theorem wrote_indirectNameSubsection {k : Nat} (hk : k < 256) (hs : shapeOf? k = some .indirect)
    (l : List (Nat × List (Nat × String))) :
    Wrote (Binary.indirectNameSubsection k l) (frames (indItems k l)) (∀ a ∈ indItems k l, Good a) := by
  intro s s' u h
  unfold Binary.indirectNameSubsection at h
  cases hl : l.isEmpty
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, s1, h1, hrest⟩ := enc_bind_ok h
    clear h
    obtain ⟨rfl, rfl, hsi⟩ := sortedNames_ok h1
    obtain ⟨o, s2, h2, h3⟩ := enc_bind_ok hrest
    obtain ⟨rfl, u', ho⟩ := sub_ok h2
    obtain ⟨⟨hlen, hent⟩, hob⟩ := wrote_vec _ (fun p => uleb p.1 ++ mapBytes (sortByIdx p.2))
      (fun p => p.1 < 2 ^ 32 ∧ MapOK (sortByIdx p.2)) (fun x => by
        intro t t' v hx
        obtain ⟨_, t1, hx1, hxa⟩ := enc_bind_ok hx
        clear hx
        obtain ⟨hi, hb1⟩ := wrote_u32 x.1 _ t t1 _ hx1
        obtain ⟨r', t2, hx2, hxb⟩ := enc_bind_ok hxa
        clear hxa
        obtain ⟨rfl, rfl, hsi'⟩ := sortedNames_ok hx2
        obtain ⟨⟨hl', he'⟩, hb2⟩ := wrote_vec _ assocBytes _
          (fun y => wrote_bind (wrote_u32 y.1 _) (wrote_name y.2)) _ _ t' v hxb
        refine ⟨⟨hi, hl', he', hsi'⟩, ?_⟩
        rw [hb2, hb1]
        simp [mapBytes]) _ {} o u' ho
    obtain ⟨hsz, hb⟩ := wrote_frame k o _ s' u h3
    obtain ⟨e1, e2⟩ := bytes_of_wrote hob
    simp only [indItems, hl, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, forall_eq]
    have eb : indBytes (sortIndirect l) =
        uleb (sortByIdx l).length ++ (sortByIdx l).flatMap fun p => uleb p.1 ++ mapBytes (sortByIdx p.2) := by
      simp [indBytes, sortIndirect, List.flatMap_map]
    rw [e1, ← eb] at hsz
    refine ⟨⟨hk, hs, hsz, readContent_indirect ⟨by simpa [sortIndirect] using hlen, ?_, ?_⟩⟩, ?_⟩
    · intro p hp
      simp only [sortIndirect, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hent q hq
    · simpa [sortIndirect, Function.comp_def] using hsi
    · rw [hb, e1, e2, eb]
      simp [frames, frame]
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := enc_pure_ok h
    simp [indItems, hl, frames]


open Silmaril.Wasm.Wax.Full.Target (Names)
open Silmaril.Wasm.Wax.Full.Binary.Decode (namePayload)

theorem nameSection_eq (n : Names) (labels : Bool) :
    Binary.nameSection n labels = (do
      let o ← Binary.sub (namePayload n labels)
      unless o.bytes.isEmpty do Binary.customSection "name" (Binary.bytes o.bytes.toList)) :=
  rfl

/-- The module-name subsection the writer writes. -/
def modItems : Option String → List Item
  | none => []
  | some m => [(0, nameBytes m, .name m)]

/-- The subsections the writer writes, in order. -/
def nameItems (n : Names) (labels : Bool) : List Item :=
  modItems n.module ++ (mapItems 1 n.functions ++ (indItems 2 n.locals ++
    ((if labels then indItems 3 n.labels else []) ++ (mapItems 4 n.types ++ (mapItems 5 n.tables ++
    (mapItems 6 n.memories ++ (mapItems 7 n.globals ++ (mapItems 8 n.elem ++ (mapItems 9 n.data ++
    (indItems 10 n.fields ++ mapItems 11 n.tags))))))))))

/-- The module-name step of the payload. -/
def modStep : Option String → Enc Unit
  | some m => do
    let s ← Binary.sub (Binary.name m)
    Binary.byte 0x00; Binary.u32 s.bytes.size "subsection size"; Binary.bytes s.bytes.toList
  | none => pure ()

/-- The payload as a sequence of steps. -/
def namePayload' (n : Names) (labels : Bool) : Enc Unit :=
  modStep n.module >>= fun _ =>
  Binary.nameSubsection 0x01 n.functions >>= fun _ =>
  Binary.indirectNameSubsection 0x02 n.locals >>= fun _ =>
  (if labels then Binary.indirectNameSubsection 0x03 n.labels else pure ()) >>= fun _ =>
  Binary.nameSubsection 0x04 n.types >>= fun _ =>
  Binary.nameSubsection 0x05 n.tables >>= fun _ =>
  Binary.nameSubsection 0x06 n.memories >>= fun _ =>
  Binary.nameSubsection 0x07 n.globals >>= fun _ =>
  Binary.nameSubsection 0x08 n.elem >>= fun _ =>
  Binary.nameSubsection 0x09 n.data >>= fun _ =>
  Binary.indirectNameSubsection 0x0A n.fields >>= fun _ =>
  Binary.nameSubsection 0x0B n.tags

theorem namePayload_eq (n : Names) (labels : Bool) : namePayload n labels = namePayload' n labels := by
  unfold namePayload namePayload'
  cases n.module <;> cases labels <;> simp [modStep, bind_assoc]

theorem wrote_items_bind {e₁ e₂ : Enc Unit} {A B : List Item}
    (h₁ : Wrote e₁ (frames A) (∀ a ∈ A, Good a)) (h₂ : Wrote e₂ (frames B) (∀ a ∈ B, Good a)) :
    Wrote (e₁ >>= fun _ => e₂) (frames (A ++ B)) (∀ a ∈ A ++ B, Good a) := by
  have := wrote_bind h₁ h₂
  simp only [frames, List.flatMap_append] at this ⊢
  exact wrote_mono this fun ⟨p, q⟩ a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact p a ha
    · exact q a ha

theorem wrote_nil_pure : Wrote (pure () : Enc Unit) (frames []) (∀ a ∈ ([] : List Item), Good a) := by
  intro s s' u h
  obtain ⟨rfl, rfl⟩ := enc_pure_ok h
  simp [frames]

theorem wrote_module (o : Option String) :
    Wrote (match o with
      | some m => do
        let s ← Binary.sub (Binary.name m)
        Binary.byte 0x00; Binary.u32 s.bytes.size "subsection size"; Binary.bytes s.bytes.toList
      | none => pure ()) (frames (modItems o)) (∀ a ∈ modItems o, Good a) := by
  cases o with
  | none => exact wrote_nil_pure
  | some m =>
    intro s s' u h
    obtain ⟨o, s1, h1, h2⟩ := enc_bind_ok h
    clear h
    obtain ⟨rfl, u', ho⟩ := sub_ok h1
    obtain ⟨hn, hob⟩ := wrote_name m {} o u' ho
    obtain ⟨hsz, hb⟩ := wrote_frame 0 o _ s' u h2
    obtain ⟨e1, e2⟩ := bytes_of_wrote hob
    rw [e1] at hsz
    simp only [modItems, List.mem_singleton, forall_eq]
    refine ⟨⟨by simp, rfl, hsz, readContent_name hn⟩, ?_⟩
    rw [hb, e1, e2]
    simp [frames, frame]


theorem wrote_namePayload (n : Names) (labels : Bool) :
    Wrote (namePayload n labels) (frames (nameItems n labels)) (∀ a ∈ nameItems n labels, Good a) := by
  rw [namePayload_eq]
  unfold namePayload' nameItems
  refine wrote_items_bind (wrote_module n.module) ?_
  refine wrote_items_bind (wrote_nameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind (wrote_indirectNameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind ?_ ?_
  · cases labels
    · exact wrote_nil_pure
    · exact wrote_indirectNameSubsection (by decide) rfl _
  refine wrote_items_bind (wrote_nameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind (wrote_nameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind (wrote_nameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind (wrote_nameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind (wrote_nameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind (wrote_nameSubsection (by decide) rfl _) ?_
  refine wrote_items_bind (wrote_indirectNameSubsection (by decide) rfl _) ?_
  exact wrote_nameSubsection (by decide) rfl _


/-! ### Ids and names of the written subsections -/

theorem idsAbove_mono : ∀ {k k' : Nat} {l : List Item}, k ≤ k' → IdsAbove k' l → IdsAbove k l
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, hk, ⟨h₁, h₂⟩ => ⟨by omega, h₂⟩

theorem idsAbove_block {k j : Nat} {A B : List Item} (hA : ∀ a ∈ A, a.1 = j) (hl : A.length ≤ 1)
    (hkj : k ≤ j) (hB : IdsAbove (j + 1) B) : IdsAbove k (A ++ B) := by
  match A, hA, hl with
  | [], _, _ => exact idsAbove_mono (by omega) hB
  | [a], hA, _ =>
    have := hA a (by simp)
    exact ⟨by omega, by rw [this]; exact hB⟩

theorem mapItems_ids (k : Nat) (l : List (Nat × String)) :
    (∀ a ∈ mapItems k l, a.1 = k) ∧ (mapItems k l).length ≤ 1 := by
  unfold mapItems; split <;> simp

theorem indItems_ids (k : Nat) (l : List (Nat × List (Nat × String))) :
    (∀ a ∈ indItems k l, a.1 = k) ∧ (indItems k l).length ≤ 1 := by
  unfold indItems; split <;> simp

theorem labelItems_ids (labels : Bool) (l : List (Nat × List (Nat × String))) :
    (∀ a ∈ (if labels then indItems 3 l else []), a.1 = 3) ∧
      (if labels then indItems 3 l else []).length ≤ 1 := by
  cases labels
  · simp
  · exact indItems_ids 3 l

theorem modItems_ids (o : Option String) : (∀ a ∈ modItems o, a.1 = 0) ∧ (modItems o).length ≤ 1 := by
  cases o <;> simp [modItems]

theorem nameItems_ids (n : Names) (labels : Bool) : IdsAbove 0 (nameItems n labels) := by
  unfold nameItems
  refine idsAbove_block (modItems_ids _).1 (modItems_ids _).2 (j := 0) (by omega) ?_
  refine idsAbove_block (mapItems_ids _ _).1 (mapItems_ids _ _).2 (j := 1) (by omega) ?_
  refine idsAbove_block (indItems_ids _ _).1 (indItems_ids _ _).2 (j := 2) (by omega) ?_
  refine idsAbove_block (labelItems_ids _ _).1 (labelItems_ids _ _).2 (j := 3) (by omega) ?_
  refine idsAbove_block (mapItems_ids _ _).1 (mapItems_ids _ _).2 (j := 4) (by omega) ?_
  refine idsAbove_block (mapItems_ids _ _).1 (mapItems_ids _ _).2 (j := 5) (by omega) ?_
  refine idsAbove_block (mapItems_ids _ _).1 (mapItems_ids _ _).2 (j := 6) (by omega) ?_
  refine idsAbove_block (mapItems_ids _ _).1 (mapItems_ids _ _).2 (j := 7) (by omega) ?_
  refine idsAbove_block (mapItems_ids _ _).1 (mapItems_ids _ _).2 (j := 8) (by omega) ?_
  refine idsAbove_block (mapItems_ids _ _).1 (mapItems_ids _ _).2 (j := 9) (by omega) ?_
  refine idsAbove_block (indItems_ids _ _).1 (indItems_ids _ _).2 (j := 10) (by omega) ?_
  have := idsAbove_block (mapItems_ids 11 n.tags).1 (mapItems_ids _ _).2 (j := 11) (k := 11)
    (B := []) (by omega) trivial
  simpa using this


def proj (a : Item) : Nat × Content := (a.1, a.2.2)

theorem foldl_mapItems (ns : NameSection) (k : Nat) (l : List (Nat × String))
    (h : ns.set (k, .map []) = ns) :
    ((mapItems k l).map proj).foldl NameSection.set ns = ns.set (k, .map (sortByIdx l)) := by
  unfold mapItems
  split
  · rename_i hl
    simp only [List.isEmpty_iff] at hl
    subst hl
    simpa [sortByIdx, sortIndirect, proj] using h.symm
  · rfl

theorem foldl_indItems (ns : NameSection) (k : Nat) (l : List (Nat × List (Nat × String)))
    (h : ns.set (k, .indirect []) = ns) :
    ((indItems k l).map proj).foldl NameSection.set ns = ns.set (k, .indirect (sortIndirect l)) := by
  unfold indItems
  split
  · rename_i hl
    simp only [List.isEmpty_iff] at hl
    subst hl
    simpa [sortByIdx, sortIndirect, proj] using h.symm
  · rfl

theorem sortIndirect_eq (l : List (Nat × List (Nat × String))) :
    sortIndirect l = sortByIdx (l.map fun p => (p.1, sortByIdx p.2)) := by
  unfold sortIndirect sortByIdx
  exact List.map_mergeSort (fun a _ b _ => rfl)

open Silmaril.Wasm.Wax.Full.Binary.Decode (namesOf Norm.names)

theorem nameItems_names (n : Names) (labels : Bool) :
    namesOf (NameSection.ofEntries ((nameItems n labels).map proj)) = Norm.names n labels := by
  unfold NameSection.ofEntries nameItems
  simp only [List.map_append, List.foldl_append]
  cases hm : n.module <;> cases labels <;>
    simp only [modItems, List.map_nil, List.map_cons, List.foldl_nil, List.foldl_cons,
      Bool.false_eq_true, ↓reduceIte] <;>
    first
    | rw [foldl_mapItems _ 1, foldl_indItems _ 2, foldl_indItems _ 3, foldl_mapItems _ 4,
        foldl_mapItems _ 5, foldl_mapItems _ 6, foldl_mapItems _ 7, foldl_mapItems _ 8,
        foldl_mapItems _ 9, foldl_indItems _ 10, foldl_mapItems _ 11]
    | rw [foldl_mapItems _ 1, foldl_indItems _ 2, foldl_mapItems _ 4,
        foldl_mapItems _ 5, foldl_mapItems _ 6, foldl_mapItems _ 7, foldl_mapItems _ 8,
        foldl_mapItems _ 9, foldl_indItems _ 10, foldl_mapItems _ 11]
  all_goals simp [namesOf, NameSection.set, Norm.names, sortIndirect_eq, hm, proj]

/-! ### The readback law -/

theorem toByteArray_eq_mk (l : List UInt8) : l.toByteArray = ⟨l.toArray⟩ :=
  ByteArray.ext (Array.ext' (by simp [List.data_toByteArray]))

/-- Whenever the writer's `name` payload succeeds (the bytes `Binary.nameSection` frames as
the `name` custom section, `nameSection_eq`), the repository's reader takes it back with no
issues, as `Norm.names`: maps sorted by index, label names dropped unless `labels`. -/
theorem readNameData_namePayload {n : Names} {labels : Bool} {o : Out}
    (h : Binary.run (namePayload n labels) = .ok o) :
    ∃ r, readNameData ⟨o.bytes.toList.toArray⟩ = .ok r ∧ r.issues = [] ∧
      namesOf r.names = Norm.names n labels := by
  have hr : (namePayload n labels).run {} = .ok ((), o) := by
    simp only [Binary.run] at h
    cases hx : (namePayload n labels).run {} with
    | error e => rw [hx] at h; cases h
    | ok p => rw [hx] at h; cases h; rfl
  obtain ⟨hg, hb⟩ := wrote_namePayload n labels {} o () hr
  have ho : o.bytes.toList.toArray = (frames (nameItems n labels)).toArray := by
    rw [hb]; simp
  refine ⟨{ entries := (nameItems n labels).map proj, issues := [] }, ?_, rfl,
    nameItems_names n labels⟩
  rw [ho, ← toByteArray_eq_mk, readNameData_frames _ hg (nameItems_ids n labels)]
  rfl

open Silmaril.Wasm.Wax.Full.Binary.Decode (Acc customName)

/-- The decoder's first `name` section, on the writer's payload, stores `Norm.names` and
reports nothing. -/
theorem custom_name {n : Names} {labels : Bool} {o : Out}
    (h : Binary.run (namePayload n labels) = .ok o) (a : Acc) (k : Nat)
    (s : Silmaril.Wasm.Wax.Full.Binary.Decode.RawSection) {base : Nat}
    (hn : customName s = .ok ("name", base, ⟨o.bytes.toList.toArray⟩)) (hfirst : a.nameRead = false) :
    a.custom k s = .ok { a with names := Norm.names n labels, nameRead := true } := by
  obtain ⟨r, hr, hi, hnm⟩ := readNameData_namePayload h
  have e : ("name" == "name") = true := by decide
  simp only [Acc.custom, hn, except_ok_bind, e, hfirst, hr, hi, hnm, Bool.false_eq_true, ↓reduceIte,
    List.map_nil, List.append_nil]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NamePayload
