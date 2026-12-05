module

public import Silmaril.Elf.Link.Storeld.Preflight.Defs
import Silmaril.X86.Link.Blob.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Preflight

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Preflight
open Silmaril.Elf.Link.Storeld.SysLoader (DigestFn FilesPresent PlanOrder)
open Silmaril.Process.LPS
open Silmaril.X86.Link (Blob)

variable {digest : DigestFn} {fs : Fs.FileSystem} {rootPath : Fs.Path} {expectedRoot : Option Digest}
variable {cert : PreflightCert digest fs rootPath expectedRoot}

private def layoutIndex (data : Layout digest fs) (bases : data.Index → Word)
    (i : (data.toClosure bases).Index) : data.Index :=
  ⟨i.val, by have h := i.isLt; simpa [Layout.toClosure] using h⟩

private theorem node_eq (data : Layout digest fs) (bases : data.Index → Word)
    (i : (data.toClosure bases).Index) :
    (data.toClosure bases).node i = (data.row (layoutIndex data bases i)).toNode
      (bases (layoutIndex data bases i)) := by
  change (Array.ofFn fun i => (data.row i).toNode (bases i))[i.val] = _
  simp [layoutIndex]

private theorem node_cast (data : Layout digest fs) (bases : data.Index → Word) (i : data.Index) :
    (data.toClosure bases).node (data.closureIndex bases i) = (data.row i).toNode (bases i) := by
  rw [node_eq]
  rfl

private theorem resolve_cast (data : Layout digest fs) (bases : data.Index → Word)
    (i j : data.Index) (slot : Nat) (h : data.resolve i slot = some j) :
    (data.toClosure bases).resolve (data.closureIndex bases i) slot =
      some (data.closureIndex bases j) := by
  unfold Layout.resolve at h
  unfold Closure.resolve
  rw [node_cast]
  cases ht : (data.row i).targets[slot]? with
  | none => simp [ht] at h
  | some k =>
    by_cases hk : k < data.rows.size
    · have e : k = j.val := by
        have hj : (⟨k, hk⟩ : data.Index) = j := by simpa [ht, hk] using h
        exact congrArg Fin.val hj
      subst k
      simp [Row.toNode, ht, Layout.toClosure, j.isLt, Layout.closureIndex]
    · simp [ht, hk] at h

theorem check_sound (bases : cert.Index → Word) (layout : SpanLayout cert bases) :
    (cert.toClosure bases).Valid := by
  obtain ⟨cap, _, _, _, _, _, _, paths, edges, resolves, _⟩ := cert.valid
  obtain ⟨align, bound, apart⟩ := layout
  constructor
  · simpa [Layout.toClosure] using cap
  · intro i
    rw [node_eq]
    exact (cert.row (layoutIndex cert.toLayout bases i)).file.parsed
  · intro i
    rw [node_eq]
    exact (cert.row (layoutIndex cert.toLayout bases i)).file.valid
  · intro i
    rw [node_eq]
    exact align _
  · intro i
    rw [node_eq]
    exact bound _
  · intro i j eq
    rw [node_eq, node_eq] at eq
    exact Fin.ext (congrArg (fun i : cert.Index => i.val) (paths _ _ eq))
  · intro i j ne
    rw [node_eq, node_eq]
    exact apart _ _ (fun h => ne (Fin.ext (congrArg (fun i : cert.Index => i.val) h)))
  · intro i
    rw [node_eq]
    exact edges _
  · intro i slot ref hr
    let k := layoutIndex cert.toLayout bases i
    have hi : cert.toLayout.closureIndex bases k = i := Fin.ext rfl
    rw [← hi, node_cast] at hr
    change (cert.row k).file.image.refs[slot]? = some ref at hr
    obtain ⟨hs, hr'⟩ := List.getElem?_eq_some_iff.mp hr
    obtain ⟨j, hj, lt, path, hash⟩ := resolves k ⟨slot, hs⟩
    have he : (cert.row k).file.image.refs[(⟨slot, hs⟩ : Fin _)] = ref := hr'
    rw [he] at path hash
    refine ⟨cert.toLayout.closureIndex bases j, ?_, lt, ?_, ?_⟩
    · rw [← hi]
      exact resolve_cast cert.toLayout bases k j slot hj
    · rwa [node_cast]
    · rwa [node_cast]

theorem files_present (bases : cert.Index → Word) {model : Model} (image : model.fsys.image = fs) :
    FilesPresent (cert.toClosure bases) model := by
  intro i
  rw [image, node_eq]
  let k := layoutIndex cert.toLayout bases i
  let file := (cert.row k).file
  change Fs.lookup fs file.image.name = some file.blob.bytes.toList
  rw [cert.valid.2.2.2.2.2.2.1 k]
  simpa [File.blob, Blob.bytes_ofBytes] using file.present

theorem bfs_order (bases : cert.Index → Word) :
    PlanOrder .upstream (cert.toClosure bases) (cert.closureOrder bases) := by
  intro _
  obtain ⟨_, _, _, _, nodup, complete, _⟩ := cert.valid
  constructor
  · exact nodup.map (fun _ _ h => Fin.ext (congrArg (fun i : (cert.toClosure bases).Index => i.val) h))
  · intro i
    exact List.mem_map.mpr ⟨layoutIndex cert.toLayout bases i, complete _, Fin.ext rfl⟩

theorem hashes_authenticated :
    (∀ i s r, (cert.row i).file.image.refs[s]? = some r →
      ∃ j, cert.toLayout.resolve i s = some j ∧
        ∃ bytes, Fs.lookup fs r.path = some bytes ∧ digest bytes = r.hash) ∧
    ∀ h, expectedRoot = some h → ∃ bytes, Fs.lookup fs rootPath = some bytes ∧ digest bytes = h := by
  obtain ⟨_, path, _, pin, _, _, names, _, _, resolves, _⟩ := cert.valid
  constructor
  · intro i s r hr
    obtain ⟨hs, he⟩ := List.getElem?_eq_some_iff.mp hr
    obtain ⟨j, hj, _, hp, hh⟩ := resolves i ⟨s, hs⟩
    have he' : (cert.row i).file.image.refs[(⟨s, hs⟩ : Fin _)] = r := he
    rw [he'] at hp hh
    refine ⟨j, hj, (cert.row j).file.bytes, ?_, ?_⟩
    · rw [hp, names j]
      exact (cert.row j).file.present
    · exact (cert.row j).file.hashed.trans hh.symm
  · intro h hh
    let file := (cert.row cert.root).file
    have hash : file.hash = h := (Option.some.inj ((pin.resolve_left (by simp [hh])).symm.trans hh))
    exact ⟨file.bytes, path ▸ file.present, file.hashed.trans hash⟩

theorem entry_mapped :
    let im := (cert.row cert.root).file.image
    im.header.entry ≠ 0 ∧ im.mapped 5 im.entryOffset 1 := by
  let file := (cert.row cert.root).file
  have hn := cert.valid.2.2.1
  have hv := file.valid
  unfold Image.Valid at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he, _, _⟩ := hv
  exact ⟨hn, he.resolve_left hn⟩

end Silmaril.Proofs.Elf.Link.Storeld.Preflight
