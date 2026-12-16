module

import Silmaril.Formats.Tar.Wire.Defs
meta import Silmaril.Formats.Tar.Wire.Defs

open Silmaril.Formats.Tar Wire

private def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

private def blockAt (bytes : ByteArray) (i : Nat) : ByteArray :=
  bytes.extract (512 * i) (512 * (i + 1))

private def expectHeader (bytes : ByteArray) (sig : Signature) : IO Header := do
  let some h := header? bytes | throw (IO.userError s!"rejected {repr sig} header")
  check (h.signature == sig && h.block.data == bytes) s!"{repr sig} block"
  return h

private def testUstar (bytes : ByteArray) : IO Unit := do
  let raw := blockAt bytes 0
  let h ← expectHeader raw .ustar
  let some [e] := decodeArchive bytes | throw (IO.userError "ustar archive")
  check (e.mode == 4095 && h.mode? == some e.mode) "special and permission bits"
  let some pre := Ustar.getter.«prefix».read? () raw | throw (IO.userError "ustar prefix")
  check (fieldBytes pre.data.data.toList == utf8 "dir") "ustar prefix bytes"
  check ((utf8 e.name).length == 104 && e.data == utf8 "data") "split pathname and payload"
  check ((header? (raw.set! 511 1)).isNone) "corrupt trailing byte"
  check ((header? (raw.extract 0 511)).isNone && (header? (raw.push 0)).isNone) "block size"
  check ((decodeArchive (bytes.extract 0 515)).isNone) "truncated data"

private def testGNU (bytes : ByteArray) : IO Unit := do
  let h ← expectHeader (blockAt bytes 0) .gnu
  let some uid := V7.getter.uid.read? () h.block.data | throw (IO.userError "uid")
  check (uid.data.data.toList == [128, 0, 0, 0, 0, 32, 1, 2] &&
    decodeOctal uid.data.data.toList == some 2097410) "big-endian uid"

private def testLongName (bytes : ByteArray) : IO Unit := do
  let _ ← expectHeader (blockAt bytes 0) .gnu
  let some [long, file] := decodeArchive bytes | throw (IO.userError "GNU long name")
  check (long.typeflag == .other 76 && long.data == List.replicate 120 98 ++ [0] &&
    file.data == utf8 "data") "GNU long name payload"

private def testStar (bytes : ByteArray) : IO Unit := do
  for i in [0, 2] do
    let h ← expectHeader (blockAt bytes i) .star
    let some a := Star.getter.atime.read? () h.block.data | throw (IO.userError "star atime")
    let some c := Star.getter.ctime.read? () h.block.data | throw (IO.userError "star ctime")
    check (a.data.data.toList == utf8 "11213575217 " && c.data == a.data) "star times"

private def testSparse (bytes : ByteArray) : IO Unit := do
  let h ← expectHeader (blockAt bytes 0) .gnu
  check (V7.getter.typeflag.read? () h.block.data == some 83) "GNU sparse flag"
  let some more := member? h.block OldGNU.defaultLayout OldGNU.field.isextended
    | throw (IO.userError "missing extension flag")
  check (more.data.data == #[1]) "extension flag"
  let some logical := member? h.block OldGNU.defaultLayout OldGNU.field.realsize
    | throw (IO.userError "missing logical size")
  check (decodeOctal logical.data.data.toList == some 200) "logical size"
  let expected := fun (i : Nat) => if i < 95 then some (2*i+1, 1) else none
  for i in List.finRange 4 do
    let p := (SparseSlot.oldGNU i).read? h.block
    check (p.bind Sparse.extent? == expected i.val) "inline extent"
  for j in [:5] do
    let some ext := block? (blockAt bytes (1+j)) | throw (IO.userError "short sparse continuation")
    let some next := member? ext SparseHeader.defaultLayout SparseHeader.field.isextended
      | throw (IO.userError "missing continuation flag")
    check (next.data.data == #[if j < 4 then 1 else 0]) "continuation flag"
    for i in List.finRange 21 do
      let some slot := (SparseSlot.extension i).read? ext | throw (IO.userError "missing slot")
      check (slot.extent? == expected (4 + 21*j + i.val)) "continued extent or unused slot"
  let offsets := (List.range 95).map fun i => toString (2*i+1)
  let map := offsets.flatMap fun off => [off, "1"]
  for i in [7, 20, 25] do
    let raw := blockAt bytes i
    let _ ← expectHeader raw .paxExtended
    let some (_, n) := parseHeader raw.data.toList | throw (IO.userError "pax sparse header")
    let start := 512 * (i+1)
    let payload := (bytes.extract start (start+n)).data.toList
    let some rs := pax? payload | throw (IO.userError "pax sparse payload")
    check (rs.flatMap PaxRecord.bytes == payload) "pax sparse bytes"
    let values := fun key => (rs.filter (·.keyword == utf8 ("GNU.sparse." ++ key))).map (·.value)
    if i == 7 then
      check (values "offset" == offsets.map utf8 && values "numbytes" == List.replicate 95 (utf8 "1"))
        "pax sparse 0.0 repeated keys"
    else if i == 20 then
      check (values "map" == [utf8 (String.intercalate "," map)]) "pax sparse 0.1 map"
    else
      check (values "major" == [utf8 "1"] && values "minor" == [utf8 "0"] &&
        values "realsize" == [utf8 "200"]) "pax sparse 1.0 metadata"
      let lines := utf8 (String.intercalate "\n" ("95" :: map) ++ "\n")
      check ((bytes.extract (28*512) (30*512)).data.toList == padRecord lines) "pax sparse 1.0 body"

private def testPax (bytes : ByteArray) : IO Unit := do
  let _ ← expectHeader (blockAt bytes 0) .paxExtended
  let some [x, file] := decodeArchive bytes | throw (IO.userError "pax archive")
  let some rs := pax? x.data | throw (IO.userError "pax payload")
  check (rs.flatMap PaxRecord.bytes == x.data) "lossless pax framing"
  check (rs.any fun r => r.keyword == utf8 "path" && r.value == List.replicate 120 98)
    "long pax path"
  check (file.data == utf8 "data") "pax member"
  check (pax? x.data.dropLast).isNone "truncated pax"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let load := fun name => IO.FS.readBinFile (System.FilePath.mk dir / name)
  let h ← expectHeader (blockAt (← load "v7.tar") 0) .v7
  check (h.mode? == some 0 && V7.getter.typeflag.read? () h.block.data == some 0) "V7 NUL"
  testUstar (← load "ustar.tar")
  testGNU (← load "gnu.tar")
  testLongName (← load "long.tar")
  testStar (← load "star.tar")
  testSparse (← load "sparse-formats.tar")
  testPax (← load "pax.tar")
  IO.println "V7, ustar, GNU, GNU long name, star, GNU sparse continuation and pax archives passed"
