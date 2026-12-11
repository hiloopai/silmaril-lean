module

public import Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Undo.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Playback

public section
namespace Silmaril.Machine.SQLite.Spec.Vacuum.Playback

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Vacuum.Undo

variable {source journal : Bytes} {sector : Nat} {nonce : UInt32} {db : File.Image}

/-- After the first `k` records, exactly the first `k` physical source pages
have been restored. Any initial bytes beyond them are unchanged. -/
theorem records_prefix (l : Layout source sector nonce journal db)
    (initial : SqliteVfs.Bytes) {k : Nat} (hk : k ≤ db.pageCount) :
    let size := db.header.pageSize
    (List.range k).foldlM (step? journal sector size nonce) initial =
      some (source.toList.take (k * size) ++ initial.drop (k * size)) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Playback.records_prefix l initial hk

/-- The layout suffices for header and record reads, checks and full reconstruction. -/
theorem run_layout (l : Layout source sector nonce journal db) (working : Bytes) :
    run? journal working = some source :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Playback.run_layout l working

/-- The same intact journal reconstructs its source from any working bytes,
including a shorter, longer or differently paged candidate. -/
theorem run_encode (h : encode? source sector nonce = some journal) (working : Bytes) :
    run? journal working = some source := by
  obtain ⟨_, layout⟩ := encode_layout h
  exact run_layout layout working

end Silmaril.Machine.SQLite.Spec.Vacuum.Playback
