module

public import Silmaril.Formats.Compression.Lossless.Lawful.Defs
public import Silmaril.Formats.Compression.Lossless.Rel.Thms
import Silmaril.Proofs.Formats.Compression.Lossless.Lawful

/-! Relational implementation validity and table lawfulness. Lawfulness
against the relation lattice (meets, compatible joins, `Set.Iic B`) is generic
in the plaintext type and lives in `Rel/Thms`, re-exported here. -/

public section

namespace Silmaril.Formats.Compression.Lossless

section Run

universe u v w

variable {ε : Type u} {α : Type v} {I : Type v} {O : Type w}

/-- Decoder soundness is monotone in the extension. -/
theorem decodeSound_mono {decode : Run ε Bytes α} {R S : Rel α} (sound : decode.DecodeSound R)
    (le : R ≤ S) : decode.DecodeSound S := by
  apply Proofs.Formats.Compression.Lossless.Lawful.decodeSound_mono <;> assumption

/-- Encoder soundness is monotone in the extension. -/
theorem encodeSound_mono {encode : Run ε α Bytes} {R S : Rel α} (sound : encode.EncodeSound R)
    (le : R ≤ S) : encode.EncodeSound S := by
  apply Proofs.Formats.Compression.Lossless.Lawful.encodeSound_mono <;> assumption

/-- A sound encoder and a sound decoder for a lawful extension are lossless. -/
theorem lossless {encode : Run ε α Bytes} {decode : Run ε Bytes α} {R : Rel α} (lawful : R.Lawful)
    (encodeSound : encode.EncodeSound R) (decodeSound : decode.DecodeSound R)
    {x y : α} {stored : Bytes} (encoded : encode x (.ok stored))
    (decoded : decode stored (.ok y)) : y = x := by
  apply Proofs.Formats.Compression.Lossless.Lawful.lossless <;> assumption

/-- A sound and complete decoder succeeds exactly on the extension. -/
theorem sound_complete_iff {decode : Run ε Bytes α} {R : Rel α} (sound : decode.DecodeSound R)
    (complete : decode.DecodeComplete R) (stored : Bytes) (x : α) :
    decode stored (.ok x) ↔ R stored x := by
  apply Proofs.Formats.Compression.Lossless.Lawful.sound_complete_iff <;> assumption

/-- Function adapters are deterministic. -/
theorem ofFunction_deterministic (f : I → Except ε O) : (Run.ofFunction f).Deterministic := by
  apply Proofs.Formats.Compression.Lossless.Lawful.ofFunction_deterministic

/-- Function adapters always produce an outcome. -/
theorem ofFunction_progress (f : I → Except ε O) : (Run.ofFunction f).Progress := by
  apply Proofs.Formats.Compression.Lossless.Lawful.ofFunction_progress

/-- Checker soundness is decoder soundness of the adapter. -/
theorem ofWhole_sound_iff {run : Checker} {e : Extension} :
    (Run.ofWhole run).DecodeSound e ↔ run.Sound e := by
  apply Proofs.Formats.Compression.Lossless.Lawful.ofWhole_sound_iff

/-- Checker adapters are deterministic. -/
theorem ofWhole_deterministic (run : Checker) : (Run.ofWhole run).Deterministic := by
  apply Proofs.Formats.Compression.Lossless.Lawful.ofWhole_deterministic

end Run

section Table

universe u

variable {α : Type u} {Id : Type}

/-- Table lawfulness is inherited downward. -/
theorem table_lawful_of_le {t u : Table α Id} (le : t.le u) (lawful : u.Lawful) : t.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Lawful.table_lawful_of_le <;> assumption

/-- A table meet is lawful when its left argument is. -/
theorem meet_lawful_left {t : Table α Id} (u : Table α Id) (lawful : t.Lawful) : (t.meet u).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Lawful.meet_lawful_left; assumption

/-- A table join is lawful when both tables are and their common bindings are compatible. -/
theorem join_lawful {t u : Table α Id} (lt : t.Lawful) (lu : u.Lawful)
    (compatible : ∀ id e f, t.lookup id = some e → u.lookup id = some f → e.Compatible f) :
    (t.join u).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Lawful.join_lawful <;> assumption

/-- Bottom fill keeps lawfulness: missing names become the lawful bottom. -/
theorem fill_lawful {Id : Type} {P : PMap α Id} (lawful : ∀ k e, P k = some e → e.Lawful) (k : Id) :
    (fill P k).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Lawful.fill_lawful; assumption

end Table

end Silmaril.Formats.Compression.Lossless
