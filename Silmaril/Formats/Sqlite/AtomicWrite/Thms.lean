module

public import Silmaril.Formats.Sqlite.AtomicWrite.Defs
public import Silmaril.Formats.Sqlite.File.PagePatch.Defs
import Silmaril.Proofs.Formats.Sqlite.AtomicWrite.Refinement

public section
namespace Silmaril.Formats.Sqlite.AtomicWrite

variable {DB Query Ret Err : Type}

/-- Starting from any represented, admitted input, replay just the acknowledged
writes in order with the same return values. The final file is still admitted
and represents the resulting logical state. -/
theorem refine_trace {p : Policy Query} {m : Model DB Query Ret Err}
    {run : Bytes → Query → Except (Refusal Err) Ret → Bytes → Prop}
    {pre post : Bytes} {db : DB} {calls : List (Query × Except (Refusal Err) Ret)}
    (sound : Sound p m run) (ready : p.Ready pre) (rep : m.represents pre db)
    (history : Trace run pre calls post) :
    p.Ready post ∧ ∃ final, Trace m.Step db (committed calls) final ∧ m.represents post final :=
  Silmaril.Proofs.Formats.Sqlite.AtomicWrite.refine_trace sound ready rep history

/-- A checked page patch gives a candidate frame once ownership is proved.
Admission, logical simulation and installation remain separate obligations. -/
theorem patch_frame {owns : Bytes → Query → Nat → Prop} {q : Query}
    {image : File.Image} {patch : File.PagePatch} {out : Bytes}
    (applied : patch.apply? image = some out)
    (owned : ∀ i, let start := patch.start image.header.pageSize
      start ≤ i ∧ i < start + patch.expected.length → owns image.source q i) :
    ByteFrame owns image.source q out :=
  Silmaril.Proofs.Formats.Sqlite.AtomicWrite.patch_frame applied owned

/-- The packed sample reader reopens to the same whole table after a definite abort. -/
theorem abort_reopen {p : Policy WriteProfile.Edit} {pre post : Bytes} {q : WriteProfile.Edit}
    {why : Refusal WriteProfile.Error} (abort : DefiniteAbort p sample pre q why post) :
    TableLeaf.open? post = TableLeaf.open? pre :=
  Silmaril.Proofs.Formats.Sqlite.AtomicWrite.abort_reopen abort

/-- Updating one present integer key in the packed sample matches one row.
Reopening returns the new typed row there and the old answer at every other key. -/
theorem update_read {p : Policy WriteProfile.Edit} {pre post : Bytes} {db : WriteProfile.Snapshot}
    {id value : Int64} {count : Nat}
    (rep : sample.represents pre db) (present : db.has id)
    (success : Success p sample pre (.update (.integer id) (.integer value)) count post) :
    count = 1 ∧ ∀ key, readRow post key =
      if key = id.toInt then some (some [.integer id, .integer value]) else readRow pre key :=
  Silmaril.Proofs.Formats.Sqlite.AtomicWrite.update_read rep present success

end Silmaril.Formats.Sqlite.AtomicWrite
