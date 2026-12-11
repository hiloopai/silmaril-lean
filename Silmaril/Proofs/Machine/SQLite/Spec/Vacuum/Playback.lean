module

public import Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Undo.Thms
import Silmaril.Machine.SqliteVfs.Thms

public section
namespace Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Playback

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Vacuum.Undo
open Silmaril.Machine Silmaril.Machine.SQLite.Spec.Vacuum.Playback

private theorem payload_bytes (journal : Bytes) (off size : Nat) (payload : List UInt8)
    (n sum : Nat) (len : payload.length = size)
    (h : (journal.toList.drop off).take (size + 8) =
      File.Write.be 4 n ++ payload ++ File.Write.be 4 sum) :
    (Bytes.mk (journal.data.extract (off + 4) (off + 4 + size))).toList = payload := by
  have window := congrArg (fun xs : List UInt8 => (xs.drop 4).take size) h
  simp [List.drop_take, List.take_take, List.drop_drop, List.append_assoc, ← len] at window
  simpa [Bytes.toList, ByteArray.data_extract, Array.toList_extract, ← len] using window

private theorem page_checksum (p : Bytes) (nonce : UInt32) :
    (checksum nonce (File.View.ofBytes p)).toNat = sampledSum nonce p.toList := by
  rw [checksum_eq_sum]
  simp [File.View.materialize, File.View.ofBytes, Bytes.length]

variable {source journal : Bytes} {sector : Nat} {nonce : UInt32} {db : File.Image}

private theorem step_bytes (l : Layout source sector nonce journal db)
    (working : SqliteVfs.Bytes) {k : Nat} (hk : k < db.pageCount) :
    let size := db.header.pageSize
    step? journal sector size nonce working k =
      some (SqliteVfs.overwrite working (k * size) ((source.toList.drop (k * size)).take size)) := by
  let size := db.header.pageSize
  let off := sector + k * (size + 8)
  let page : Bytes := ⟨journal.data.extract (off + 4) (off + 4 + size)⟩
  obtain ⟨p, _, _, len, sum, frame, key, check⟩ := l.records k hk
  have data : page.toList = (db.source.toList.drop (k * size)).take size :=
    payload_bytes _ _ _ _ _ _ len frame
  -- Equality of the payload comes from the frame. It implies checksum agreement.
  have agrees : (checksum nonce (File.View.ofBytes page)).toNat = (checksum nonce p).toNat := by
    rw [page_checksum, data, sum]
  simp only [size, off, page] at agrees data
  simp [step?, key, check, agrees, guard, data, l.original]

theorem records_prefix (l : Layout source sector nonce journal db)
    (initial : SqliteVfs.Bytes) {k : Nat} (hk : k ≤ db.pageCount) :
    let size := db.header.pageSize
    (List.range k).foldlM (step? journal sector size nonce) initial =
      some (source.toList.take (k * size) ++ initial.drop (k * size)) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    simp only [bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
    rw [step_bytes l _ (by omega), Nat.succ_mul]
    have fits : k * db.header.pageSize ≤ source.length :=
      l.sourceSize ▸ Nat.mul_le_mul_right _ (by omega)
    obtain ⟨_, _, _, width, _⟩ := l.records k (by omega)
    rw [l.original] at width
    simp [SqliteVfs.overwrite, width, List.take_add, List.drop_append, List.drop_drop, List.drop_take, fits]

theorem run_layout (l : Layout source sector nonce journal db) (working : Bytes) :
    run? journal working = some source := by
  have fields := l.fields
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  obtain ⟨_, seed, count, sec, size⟩ := fields
  have head : journal.data.extract 0 sector =
      (header db.pageCount db.header.pageSize sector nonce).data := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa [ByteArray.data_extract, Array.toList_extract, Bytes.toList] using l.headerBytes
  let stop := sector + db.pageCount * (db.header.pageSize + 8)
  have tail : journal.data.extract stop journal.length = (Bytes.replicate 8 0).data := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    have h := l.trailer
    change journal.toList.drop stop = _ at h
    simp [ByteArray.data_extract, Array.toList_extract, ← Bytes.toList.eq_1, h, l.length, stop]
  -- At the last slot there are no resized working bytes left.
  have complete := records_prefix l (SqliteVfs.resize working.toList source.length) (Nat.le_refl db.pageCount)
  have full : source.toList.take source.length = source.toList := List.take_of_length_le (by simp)
  have empty : (SqliteVfs.resize working.toList source.length).drop source.length = [] := by
    simp [SqliteVfs.resize_length]
  simp only [← l.sourceSize, full, empty, List.append_nil] at complete
  simp only [stop, l.length] at tail
  simp [run?, seed, count, sec, size, UInt32.ofNat_toNat, l.geometry.1, l.geometry.2,
    l.count.1, l.count.2.1, guard, head, tail, l.length, ← l.sourceSize, complete]

end Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Playback
