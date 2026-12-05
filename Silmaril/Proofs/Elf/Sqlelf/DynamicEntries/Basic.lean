module

public import Silmaril.Elf.Sqlelf.DynamicEntries.Defs
public import Silmaril.Elf.Parse.Thms
public import Silmaril.Elf.Link.Dyn.Elf.Thms
public import Silmaril.Elf.CAbi.Records.Dynamic.Thms
public import Silmaril.Elf.CAbi.Records.Loader.Thms
public import Silmaril.X86.Link.Blob.Thms
public import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Elf.Sqlelf.DynamicEntries

open Silmaril.Elf (Parses File Dyn parse PT_DYNAMIC PT_INTERP)
open Silmaril.Elf.Link.DynElf (Rd blobRead)
open Silmaril.Elf.Sqlelf
open Silmaril.Elf.Sqlelf.DynamicEntries
open Silmaril.Elf.CAbi.Records
open Silmaril.Formats.ELF (ProgramHeader readHeader readProgramHeaders)
open Silmaril.X86.Link (Blob)

theorem ofBlob_invalid_iff (path : String) (F : Blob) :
    ofBlob path F = .invalid ↔ parse F = none := by
  unfold ofBlob ofFile
  cases parse F with
  | none => simp
  | some A =>
    simp only [reduceCtorEq, iff_false]
    split
    · cases A.phdrs.find? (·.kind == PT_DYNAMIC) with
      | none => exact fun h => by cases h
      | some ptDyn =>
        by_cases hmatch : Headers.dynamicTableMatchesLief F.bytes A ptDyn = true
        · simp only [hmatch, ite_true]
          cases A.dynamic.mapM (row? path A.header.machine) <;>
            cases Silmaril.Formats.ELF.readLE F.bytes (ptDyn.offset + 16 * A.dynamic.length + 8) 8 <;>
            exact fun h => by cases h
        · simp only [hmatch]
          exact fun h => by cases h
    · exact fun h => by cases h

theorem row?_eq_some {path : String} {machine : Nat} {d : Dyn} {r : DynamicEntryRow}
    (h : row? path machine d = some r) :
    r.path = path ∧ tagName? machine d.tag = some r.tag ∧ r.value = d.val := by
  unfold row? at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  exact ⟨rfl, ht, rfl⟩

theorem tagName?_dynTag (machine : Nat) (tag : DynTag) :
    tagName? machine tag.raw.toUInt64.toNat = some (dynTagName tag) := by
  unfold tagName?
  have hlt : tag.raw.toUInt64.toNat < 2 ^ 64 := UInt64.toNat_lt _
  simp only [hlt, ite_true, UInt64.ofNat_toNat]
  change (match DynTag.ofRaw tag.raw with
    | some tag => some (dynTagName tag)
    | none => if machine ≠ EM_IA_64 then osTagName? tag.raw.toUInt64.toNat else none) =
    some (dynTagName tag)
  rw [DynTag.ofRaw_raw]

theorem mapM_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      List.Forall₂ (fun y x => f x = some y) ys xs
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys', hys', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact .cons hy (mapM_forall₂ hys')

theorem ofFile_rows_none_dynamic {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    (hprof : Silmaril.Elf.Parse.PhdrsProfile A.header)
    (hmax : A.header.programCount ≤ Headers.maxSegments)
    (hnone : A.phdrs.find? (·.kind == PT_DYNAMIC) = none) :
    ofFile path bytes A = .rows ⟨[]⟩ := by
  simp [ofFile, hprof, hmax, hnone]

theorem ofFile_rows_cases {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : DynamicEntriesTable String} (h : ofFile path bytes A = .rows t) :
    Silmaril.Elf.Parse.PhdrsProfile A.header ∧ A.header.programCount ≤ Headers.maxSegments ∧
      ((A.phdrs.find? (·.kind == PT_DYNAMIC) = none ∧ t.rows = []) ∨
       ∃ ptDyn rs nullVal,
         A.phdrs.find? (·.kind == PT_DYNAMIC) = some ptDyn ∧
         Headers.dynamicTableMatchesLief bytes A ptDyn = true ∧
         List.Forall₂ (fun r d => row? path A.header.machine d = some r) rs A.dynamic ∧
         Silmaril.Formats.ELF.readLE bytes (ptDyn.offset + 16 * A.dynamic.length + 8) 8 =
           some nullVal ∧
         t.rows = rs ++ [⟨path, "NULL", nullVal⟩]) := by
  unfold ofFile at h
  split at h
  · rename_i hcond
    obtain ⟨hprof, hmax⟩ := hcond
    refine ⟨hprof, hmax, ?_⟩
    cases hfind : A.phdrs.find? (·.kind == PT_DYNAMIC) with
    | none =>
      rw [hfind] at h
      cases h
      exact Or.inl ⟨rfl, rfl⟩
    | some ptDyn =>
      rw [hfind] at h
      dsimp only at h
      cases hmatch : Headers.dynamicTableMatchesLief bytes A ptDyn with
      | false =>
        rw [hmatch] at h
        simp at h
      | true =>
        rw [hmatch] at h
        simp only [ite_true] at h
        cases hmap : A.dynamic.mapM (row? path A.header.machine) with
        | none =>
          rw [hmap] at h
          cases h
        | some rs =>
          rw [hmap] at h
          cases hnull : Silmaril.Formats.ELF.readLE bytes
              (ptDyn.offset + 16 * A.dynamic.length + 8) 8 with
          | none =>
            rw [hnull] at h
            cases h
          | some nullVal =>
            rw [hnull] at h
            cases h
            exact Or.inr ⟨ptDyn, rs, nullVal, rfl, hmatch, mapM_forall₂ hmap, hnull, rfl⟩
  · cases h

theorem ofBlob_rows {path : String} {F : Blob} {t : DynamicEntriesTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A, Parses F A ∧ ofFile path F.bytes A = .rows t := by
  unfold ofBlob at h
  cases hA : parse F with
  | none => rw [hA] at h; cases h
  | some A => rw [hA] at h; exact ⟨A, hA, h⟩

private theorem parses_dynamic {F : Blob} {A : File} (hA : Parses F A) :
    (Silmaril.Elf.Parse.dynamic A.phdrs).run (blobRead F) = some A.dynamic := by
  unfold Parses parse Silmaril.Elf.read at hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨h, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨phs, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨shs, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨secs, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨dyn, hdyn, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨ip, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨needed, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨soname, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  change Rd.run (blobRead F) (Rd.bind _ _) = some A at hA
  rw [Rd.run_bind] at hA
  obtain ⟨runpath, _, hA⟩ := Option.bind_eq_some_iff.mp hA
  have hEq := Option.some.inj hA
  subst hEq
  exact hdyn

private theorem readLE_toKBytes_eq_blobRead (F : Blob) (off w : Nat) (hw : w ≠ 0) :
    (toKBytes F).readLE off w = blobRead F off w := by
  show (if off + w ≤ F.len then some ((F.n >>> (8 * off)) % 2 ^ (8 * w)) else none) =
    (if w = 0 ∨ off + w ≤ F.len then some ((F.n >>> (8 * off)) % 2 ^ (8 * w)) else none)
  by_cases hle : off + w ≤ F.len
  · simp [hle]
  · simp [hle, hw]

private theorem rd_le_run (r : Nat → Nat → Option Nat) (off w : Nat) :
    Rd.run r (Rd.le off w) = r off w := by
  unfold Rd.le Rd.run
  cases r off w <;> rfl

private theorem dynFrom_run_blobRead_eq_toKBytes (F : Blob) :
    ∀ (off count : Nat),
      Rd.run (blobRead F) (Silmaril.Elf.Link.DynElf.Elf.dynFrom off count) =
        Rd.run (toKBytes F).readLE (Silmaril.Elf.Link.DynElf.Elf.dynFrom off count)
  | _, 0 => rfl
  | off, count + 1 => by
    simp only [Silmaril.Elf.Link.DynElf.Elf.dynFrom, Silmaril.Elf.Link.DynElf.Elf.u64]
    change Rd.run (blobRead F) (Rd.bind (Rd.le off 8) _) =
      Rd.run (toKBytes F).readLE (Rd.bind (Rd.le off 8) _)
    rw [Rd.run_bind, Rd.run_bind, rd_le_run, rd_le_run,
      readLE_toKBytes_eq_blobRead F off 8 (by decide)]
    cases blobRead F off 8 with
    | none => rfl
    | some tag =>
      simp only [Option.bind_some]
      by_cases htag : tag = 0
      · simp only [htag, ite_true]; rfl
      · simp only [htag, ite_false]
        change Rd.run (blobRead F) (Rd.bind (Rd.le (off + 8) 8) _) =
          Rd.run (toKBytes F).readLE (Rd.bind (Rd.le (off + 8) 8) _)
        rw [Rd.run_bind, Rd.run_bind, rd_le_run, rd_le_run,
          readLE_toKBytes_eq_blobRead F (off + 8) 8 (by decide)]
        cases blobRead F (off + 8) 8 with
        | none => rfl
        | some val =>
          simp only [Option.bind_some]
          change Rd.run (blobRead F) (Rd.bind (Silmaril.Elf.Link.DynElf.Elf.dynFrom (off + 16) count) _) =
            Rd.run (toKBytes F).readLE (Rd.bind (Silmaril.Elf.Link.DynElf.Elf.dynFrom (off + 16) count) _)
          rw [Rd.run_bind, Rd.run_bind, dynFrom_run_blobRead_eq_toKBytes F (off + 16) count]
          cases Rd.run (toKBytes F).readLE (Silmaril.Elf.Link.DynElf.Elf.dynFrom (off + 16) count) <;> rfl

private theorem readArray_null_tag {bytes : Silmaril.Elf.CAbi.Records.Bytes} :
    ∀ {off count : Nat} {raws : List Elf64_Dyn},
      Elf64_Dyn.readArray bytes off count = some raws →
      raws.length < count →
      Wire.readI64 bytes (off + 16 * raws.length) = some Constants.Dynamic.DT_NULL
  | _, 0, _, _, hlt => by omega
  | off, count + 1, raws, h, hlt => by
    unfold Elf64_Dyn.readArray at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases h0 : t = Constants.Dynamic.DT_NULL
    · subst h0
      simp only [ite_true, Option.pure_def, Option.some.injEq] at h
      subst h
      simpa using ht
    · simp only [h0, ite_false] at h
      obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      have hlt' : rest.length < count := by simp at hlt; omega
      have ih := readArray_null_tag hrest hlt'
      have hoff : off + 16 + 16 * rest.length = off + 16 * (rest.length + 1) := by omega
      rw [hoff] at ih
      exact ih

private theorem dynamicTableMatchesLief_lt_fileSize {bytes : Silmaril.Formats.ELF.Bytes}
    {A : File} {ptDyn : ProgramHeader}
    (h : Headers.dynamicTableMatchesLief bytes A ptDyn = true) :
    A.dynamic.length < ptDyn.fileSize / 16 := by
  unfold Headers.dynamicTableMatchesLief at h
  cases hlast : (A.phdrs.filter (Headers.wrapsDynamic ptDyn)).getLast? with
  | none => rw [hlast] at h; cases h
  | some loadSeg =>
    rw [hlast] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2

private theorem readU64_of_readLE_blob {F : Blob} {off val : Nat}
    (h : Silmaril.Formats.ELF.readLE F.bytes off 8 = some val) :
    Wire.readU64 (toKBytes F) off = some (UInt64.ofNat val) ∧
      (UInt64.ofNat val).toNat = val := by
  have hlen : Silmaril.Formats.ELF.readLE F.bytes off 8 = Blob.readLEN F.n F.len off 8 :=
    Blob.readLE_bytesOf F.n F.len off 8
  rw [hlen] at h
  have hval_lt : val < 2 ^ 64 := by
    unfold Blob.readLEN at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact Nat.mod_lt _ (by decide)
    · cases h
  have hk : (toKBytes F).readLE off 8 = some val := by
    rw [readLE_toKBytes_eq_blobRead F off 8 (by decide)]
    exact h
  exact ⟨by simp [Wire.readU64, hk], UInt64.toNat_ofNat_of_lt hval_lt⟩

private theorem forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

theorem ofBlob_rows_provenance {path : String} {F : Blob} {t : DynamicEntriesTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A, Parses F A ∧
      readHeader F.bytes = some A.header ∧
      readProgramHeaders F.bytes A.header = some A.phdrs ∧
      ((A.phdrs.find? (·.kind == PT_DYNAMIC) = none ∧ A.dynamic = [] ∧ t.rows = []) ∨
       ∃ ptDyn raws nullRaw,
         A.phdrs.find? (·.kind == PT_DYNAMIC) = some ptDyn ∧
         Headers.dynamicTableMatchesLief F.bytes A ptDyn = true ∧
         Elf64_Dyn.readArray (toKBytes F) ptDyn.offset (ptDyn.fileSize / 16) = some raws ∧
         A.dynamic = raws.map Elf64_Dyn.toAst ∧
         Elf64_Dyn.decode (toKBytes F) (ptDyn.offset + 16 * raws.length) = some nullRaw ∧
         nullRaw.d_tag = Constants.Dynamic.DT_NULL ∧
         List.Forall₂
           (fun r d =>
             r.path = path ∧
             tagName? A.header.machine d.d_tag.toUInt64.toNat = some r.tag ∧
             r.value = d.d_un.toNat ∧
             r.value = d.d_val.toNat ∧
             r.value = d.d_ptr.fileAddr.toNat)
           t.rows (raws ++ [nullRaw])) := by
  obtain ⟨A, hA, hf⟩ := ofBlob_rows h
  obtain ⟨hprof, -, hcases⟩ := ofFile_rows_cases hf
  have hhd := hA.readHeader
  have hph := hA.readProgramHeaders hprof
  have hdyn := parses_dynamic hA
  refine ⟨A, hA, hhd, hph, ?_⟩
  rcases hcases with ⟨hnone, hnil⟩ | ⟨ptDyn, rs, nullVal, hfind, hmatch, hfor, hnullRead, htrows⟩
  · left
    have hdyn_nil : A.dynamic = [] := by
      unfold Silmaril.Elf.Parse.dynamic at hdyn
      rw [hnone] at hdyn
      exact (Option.some.inj hdyn).symm
    exact ⟨hnone, hdyn_nil, hnil⟩
  · right
    have hdyn_from :
        (Rd.run (toKBytes F).readLE
          (Silmaril.Elf.Link.DynElf.Elf.dynFrom ptDyn.offset (ptDyn.fileSize / 16))).map
          (List.map fun (t, v) => (⟨t, v⟩ : Dyn)) = some A.dynamic := by
      unfold Silmaril.Elf.Parse.dynamic at hdyn
      rw [hfind] at hdyn
      change Rd.run (blobRead F) (Rd.bind _ _) = some A.dynamic at hdyn
      rw [Rd.run_bind, dynFrom_run_blobRead_eq_toKBytes] at hdyn
      cases hrun : Rd.run (toKBytes F).readLE
          (Silmaril.Elf.Link.DynElf.Elf.dynFrom ptDyn.offset (ptDyn.fileSize / 16)) with
      | none => rw [hrun] at hdyn; cases hdyn
      | some es =>
        rw [hrun] at hdyn
        simp only [Option.bind_some] at hdyn
        exact congrArg some (Option.some.inj hdyn)
    rw [Elf64_Dyn.dynFrom_run_ast] at hdyn_from
    cases hread : Elf64_Dyn.readArray (toKBytes F) ptDyn.offset (ptDyn.fileSize / 16) with
    | none => rw [hread] at hdyn_from; cases hdyn_from
    | some raws =>
      rw [hread] at hdyn_from
      simp only [Option.map_some, Option.some.injEq] at hdyn_from
      have hdyn_eq : A.dynamic = raws.map Elf64_Dyn.toAst := hdyn_from.symm
      have hlen_eq : A.dynamic.length = raws.length := by rw [hdyn_eq, List.length_map]
      have hlt : raws.length < ptDyn.fileSize / 16 := by
        rw [← hlen_eq]
        exact dynamicTableMatchesLief_lt_fileSize hmatch
      have hnull_tag : Wire.readI64 (toKBytes F) (ptDyn.offset + 16 * raws.length) =
          some Constants.Dynamic.DT_NULL := readArray_null_tag hread hlt
      rw [hlen_eq] at hnullRead
      obtain ⟨hnull_u64, hnull_val_eq⟩ := readU64_of_readLE_blob hnullRead
      let nullRaw : Elf64_Dyn := ⟨Constants.Dynamic.DT_NULL, UInt64.ofNat nullVal⟩
      have hdec : Elf64_Dyn.decode (toKBytes F) (ptDyn.offset + 16 * raws.length) = some nullRaw := by
        simp [Elf64_Dyn.decode, hnull_tag, hnull_u64, nullRaw]
      have hfor_raws :
          List.Forall₂
            (fun r d =>
              r.path = path ∧
              tagName? A.header.machine d.d_tag.toUInt64.toNat = some r.tag ∧
              r.value = d.d_un.toNat ∧
              r.value = d.d_val.toNat ∧
              r.value = d.d_ptr.fileAddr.toNat)
            rs raws := by
        rw [hdyn_eq] at hfor
        have hfor' := List.forall₂_map_right_iff.mp hfor
        exact hfor'.imp fun {r d} hr => by
          obtain ⟨hp, ht, hv⟩ := row?_eq_some hr
          exact ⟨hp, ht, hv, hv, hv⟩
      have hfor_null :
          List.Forall₂
            (fun (r : DynamicEntryRow) (d : Elf64_Dyn) =>
              r.path = path ∧
              tagName? A.header.machine d.d_tag.toUInt64.toNat = some r.tag ∧
              r.value = d.d_un.toNat ∧
              r.value = d.d_val.toNat ∧
              r.value = d.d_ptr.fileAddr.toNat)
            [⟨path, "NULL", nullVal⟩] [nullRaw] := by
        refine List.Forall₂.cons ?_ .nil
        have htag0 : tagName? A.header.machine Constants.Dynamic.DT_NULL.toUInt64.toNat = some "NULL" := by
          simpa [DynTag.raw, dynTagName] using tagName?_dynTag A.header.machine .null
        exact ⟨rfl, htag0, hnull_val_eq.symm, hnull_val_eq.symm, hnull_val_eq.symm⟩
      refine ⟨ptDyn, raws, nullRaw, hfind, hmatch, hread, hdyn_eq, hdec, rfl, ?_⟩
      rw [htrows]
      exact forall₂_append hfor_raws hfor_null

theorem ofBlob_rows_headers_agreement {path : String} {F : Blob} {t : DynamicEntriesTable String}
    {A : File} {ptDyn : ProgramHeader}
    (h : ofBlob path F = .rows t)
    (hA : Parses F A)
    (hdynType : A.header.fileType = Silmaril.Elf.CAbi.Header.ET_DYN.toNat)
    (hnoInterp : A.phdrs.any (·.kind == PT_INTERP) = false)
    (hfind : A.phdrs.find? (·.kind == PT_DYNAMIC) = some ptDyn) :
    Headers.isPie? F.bytes A =
      some (match A.dynamic.find? (·.tag == Headers.DT_FLAGS_1) with
            | some d => (d.val &&& Headers.DF_1_PIE) != 0
            | none => false) := by
  obtain ⟨A', hA', hf⟩ := ofBlob_rows h
  have hEq : A' = A := Silmaril.Elf.parses_unique hA' hA
  subst hEq
  obtain ⟨hprof, hmax, hcases⟩ := ofFile_rows_cases hf
  rcases hcases with ⟨hnone, -⟩ | ⟨ptDyn', -, -, hfind', hmatch, -⟩
  · rw [hfind] at hnone; cases hnone
  · rw [hfind] at hfind'; cases hfind'
    unfold Headers.isPie?
    simp only [hdynType, ne_eq, not_true_eq_false, ite_false, hprof, hmax, and_self, ite_true,
      hnoInterp, Bool.false_eq_true, hfind, hmatch]
    cases A'.dynamic.find? (·.tag == Headers.DT_FLAGS_1) <;> rfl

end Silmaril.Proofs.Elf.Sqlelf.DynamicEntries
