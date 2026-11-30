module

public import Silmaril.Elf.Corpus.SqliteLeaves.Artifact.Defs
public import Silmaril.Elf.Corpus.SqliteLeaves.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteLeaves.Run
import Init.Omega

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Byte Word MState)
open Silmaril.X86.Ext (Returns Loaded)
open Silmaril.X86.Link (Blob)
open Silmaril.Elf.Link.DynElf (blobRead)

private theorem valueLE_injective {a b : List Byte} (len : a.length = b.length)
    (value : Blob.valueLE a = Blob.valueLE b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have hx := x.isLt
      have hy := y.isLt
      simp only [Blob.valueLE] at value
      have head : x = y := BitVec.eq_of_toNat_eq (by omega)
      have tail : Blob.valueLE xs = Blob.valueLE ys := by omega
      exact congrArg₂ List.cons head (ih (by simpa using len) tail)

theorem extract_sound {file : Blob} {p : Profile} {e : Entry} {base off : Nat}
    (origin : FileEntry file p e base off) (relocations : FileRelocations file p) :
    extractFunction file p e base = some (off, elfFunction p e e.code) := by
  have checked : (relocationReader p).run (blobRead file) = some () := relocations
  simp only [extractFunction, Option.bind_eq_bind, origin.1, Option.bind_some, checked, origin.2]
  cases e <;> rfl

theorem replay_sound {file : Blob} {p : Profile} {e : Entry} {off : Nat} {base exit : Word}
    {m : MState} (row : Candidate) (code : List Byte)
    (accepted : accepts p e row code = true)
    (fileEntry : FileEntry file p e base.toNat off)
    (mapped : MappedFromFile file off code.length m (base + BitVec.ofNat 64 (e.address p)))
    (rip : m.core.rip = base + BitVec.ofNat 64 (e.address p))
    (call : CallReady m exit) : Returns exit m (e.final m exit) := by
  let f := elfFunction p e code
  have checked : check f row.request = some e := (of_decide_eq_true accepted).2.2
  have eq : code = e.code := check_body checked
  obtain ⟨fetched, len, read, loaded⟩ := mapped
  rw [eq, fileEntry.2, Option.some.injEq] at read
  have same : fetched = code := valueLE_injective len (by simpa only [eq] using read.symm)
  rw [same] at loaded
  exact function_returns checked (bias := base) loaded rip call

end Silmaril.Elf.Corpus.SqliteLeaves
