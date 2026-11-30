module

import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.Thms
meta import Silmaril.Machine.SqliteVfs.Defs
meta import Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.Defs
meta import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Defs
meta import Silmaril.Formats.Sqlite.Shell.Defs
meta import Silmaril.Formats.Sqlite.TableLeaf.Defs
meta import Silmaril.Machine.SqliteVfs.FileView.VdbeLeaf.Defs

namespace Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks

open Silmaril.Formats.Sqlite
open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SqliteVfs.ReadSplit.Fragments (readFragments)

/-- A 512-byte table leaf with one cell, `(id 7, amount 256)`, at the end of
the page. The two-byte body `01 00` makes the last page byte a real zero. -/
private def leaf : Bytes :=
  [13, 0, 0, 0, 1, 1, 249, 0, 1, 249] ++ List.replicate 495 0 ++ [5, 7, 3, 0, 2, 1, 0]

#guard leaf.length = 512 && leaf.getLast? = some 0

/-- Page 2 of a two-page file, open read-only on generation 0. -/
private def file (bytes : Bytes) : FileState := { bytes, openMode := some .readOnly }
private def complete : FileState := file (List.replicate 512 0 ++ leaf)
/-- The same file without its last byte, which is the leaf's real zero. -/
private def missing : FileState := file (List.replicate 512 0 ++ leaf.dropLast)
private def handle : Handle := ⟨0⟩

private def split (handler : Handler FileState) (state : FileState) (first : Nat) :=
  readFragments handler handle state 512 first [512 - first]

private def leafQuery (bytes : Bytes) (sql : String) : Except QueryError Shell.Result :=
  query (File.View.ofBytes (Silmaril.Formats.Bytes.ofList bytes)) 0 sql

private def rows (bytes : Bytes) (sql : String) : Option (List (List Int)) :=
  match leafQuery bytes sql with
  | .ok result => some result.rows
  | .error _ => none

private def point := "select amount,id from sample where id=7"

#guard rows leaf point = some [[256, 7]]
#guard rows leaf "select id from sample where id=8" = some []

-- Every two-chunk split of the complete page returns the full leaf.
#guard (List.range 511).all fun i => (split (readOnly 1024) complete (i + 1)).reply == some (.ok leaf)

-- Removing the last byte keeps every padded buffer equal to the leaf, so the
-- frontend still answers the point query. Only the reply kind records the gap.
#guard (List.range 511).all fun i => (split (readOnly 1024) missing (i + 1)).reply == some (.shortRead leaf)
#guard match (split (readOnly 1024) missing 300).trace with
  | [⟨.read _ 512 300, (reply₁ : ReadReply)⟩, ⟨.read _ 812 212, (reply₂ : ReadReply)⟩] =>
    reply₁ == .ok (leaf.take 300) && reply₂ == .shortRead (leaf.drop 300)
  | _ => false
#guard rows (match (split (readOnly 1024) missing 300).reply with
  | some (.shortRead padded) => padded
  | _ => []) point = some [[256, 7]]

-- The same distinction in the kernel, at the reply of one read.
example : readBacking [1, 0] 0 3 = .shortRead [1, 0, 0] := by decide
example : readBacking [1, 0, 0] 0 3 = .ok [1, 0, 0] := by decide

/-- After each read the handler overwrites part of its own view: the chunk it
just returned, or with `ahead` the bytes the next chunk will request. -/
private def scribbling (ahead : Bool) : Handler FileState := fun state request =>
  match request with
  | .read handle offset count =>
    let (reply, after) := readOnly 1024 state (.read handle offset count)
    let start := if ahead then offset.toNat + count.toNat else offset.toNat
    (reply, { after with bytes := overwrite after.bytes start (List.replicate count.toNat 255) })
  | other => readOnly 1024 state other

-- A view that changes outside the next chunk keeps that chunk's local reference.
#guard (List.range 511).all fun i => (split (scribbling false) complete (i + 1)).reply == some (.ok leaf)
#guard (split (scribbling false) complete 256).file.bytes != complete.bytes
-- A view that changes inside the next chunk does not.
#guard (split (scribbling true) complete 256).reply ==
  some (.ok (leaf.take 256 ++ List.replicate 256 255))

#print axioms ordered_chunk_reads_leaf_query

end Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks
