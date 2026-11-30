module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
public import Silmaril.Formats.Sqlite.Integrity.Fixtures.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
public meta import Silmaril.Formats.Sqlite.Integrity.Fixtures.Defs

/-! # Byte-level fixtures

`data/valid.db`, `data/foreign-key.db`, `data/text.db`, `data/raw-text.db`
and `data/integer-text.db` were written by stock SQLite
(generator in `data/README.md`; hashes and native verdicts in the topic
`README.md`). Each check below runs the untrusted decoder, checks its output
against `Realizes`, and runs the abstract check: `checkFile`. The edited files exist only here, in
memory; they are never given to native SQLite.

These are evaluated regression checks (`#guard`), not kernel proofs: the
kernel does not evaluate the varint and record readers in reasonable time.
The decoded-level verdicts in `Fixtures/Thms.lean` are kernel-checked. -/
namespace Silmaril.Formats.Sqlite.Integrity.Fixtures.Files

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Fixtures

def valid : Bytes := ⟨include_bytes "data/valid.db"⟩
def foreignKey : Bytes := ⟨include_bytes "data/foreign-key.db"⟩
def text : Bytes := ⟨include_bytes "data/text.db"⟩
def rawText : Bytes := ⟨include_bytes "data/raw-text.db"⟩
def integerText : Bytes := ⟨include_bytes "data/integer-text.db"⟩

def run (profile : Profile) (policy : Policy) (file : Bytes) : FileVerdict :=
  checkFile decode? profile policy interp file

def setByte (file : Bytes) (offset : Nat) (byte : UInt8) : Bytes := ⟨file.data.set! offset byte⟩
def appendZeros (file : Bytes) (count : Nat) : Bytes :=
  ⟨file.data ++ ⟨Array.replicate count 0⟩⟩

/-- The file offset of the first body byte of the first cell on `page` whose
record is `record`, for a one-byte payload-length varint, `skip` further
cell-header bytes and a three-byte record header. -/
def valueOffset (file : Bytes) (page : Nat) (skip : Nat) (record : List Value) : Nat :=
  match (decode? file).bind (·.leaf? page) with
  | some leaf =>
    match leaf.cells.find? (·.record == record) with
    | some cell => (page - 1) * 512 + cell.offset + 1 + skip + 3
    | none => 0
  | none => 0

/-- The first offset at which `pattern` occurs in `file`, or 0. -/
def find (file : Bytes) (pattern : String) : Nat :=
  let bytes := pattern.toUTF8.data.toList
  ((List.range file.data.size).find? fun i =>
    (List.range bytes.length).all fun j => file.data[i + j]? == bytes[j]?).getD 0

/-! ## Stock files -/

#guard (decode? valid).isSome
#guard run .quick {} valid == .checked .pass
#guard run .full {} valid == .checked .pass
-- Stock SQLite left no trailing data and zero unallocated bytes in this file.
#guard run .full strict valid == .checked .pass
#guard run .full {} foreignKey == .checked .pass
#guard ((decode? foreignKey).map (foreignKeysOk interp)) == some false
#guard ((decode? valid).map (foreignKeysOk interp)) == some true

/-! ## Quick passes, full fails -/

/-- `qp`'s entry for row 3 says 7 (row 3 holds 2). Values 0 and 1 have no
body bytes in schema format 4, so the edit targets a 2. -/
def indexEdited : Bytes := setByte valid (valueOffset valid 5 0 [.integer 2, .integer 3]) 7
#guard run .quick {} indexEdited == .checked .pass
#guard run .full {} indexEdited == .checked (.invalid (.index "qp"))

/-- `p` row 2 and its `pc` entry both say 10, duplicating row 1. -/
def uniqueEdited : Bytes :=
  let p := setByte valid (valueOffset valid 2 1 [.null, .integer 20]) 10
  setByte p (valueOffset valid 3 0 [.integer 20, .integer 2]) 10
#guard run .quick {} uniqueEdited == .checked .pass
#guard run .full {} uniqueEdited == .checked (.invalid (.unique "pc"))

/-! ## Invalid or unsupported in both -/

-- Page 2's fragment count says 1.
#guard run .quick {} (setByte valid (512 + 7) 1) == .checked (.invalid (.page 2))
-- Page 5's type byte says 7: not a b-tree page.
#guard run .quick {} (setByte valid (4 * 512) 7) == .checked (.invalid (.page 5))
-- Page 5's type byte says 2: an index interior page, outside the slice.
#guard run .quick {} (setByte valid (4 * 512) 2) == .checked (.unsupported .interiorPage)
-- Read and write versions 2: WAL mode, outside the slice.
#guard run .quick {} (setByte (setByte valid 18 2) 19 2) == .checked (.unsupported .journalMode)
-- Page size 1024 for a file of 512-byte pages: six pages no longer fit.
#guard run .quick {} (setByte (setByte valid 16 4) 17 0) == .checked (.invalid .geometry)
-- A wrong magic string: not a database file, so nothing realizes it.
#guard run .quick {} (setByte valid 0 0) == .undecoded

/-! ## Schema rows against their SQL

Schema row 4 of `valid.db` is `('index', 'qp', 'q', 5, 'CREATE INDEX qp ON q(p)')`;
its text columns lie together as `indexqpq`. -/

def qpRow : Nat := find valid "indexqpq"
#guard qpRow != 0
-- The row's name says `qx` while the SQL creates `qp`.
#guard run .quick {} (setByte valid (qpRow + 6) 'x'.toUInt8) == .checked (.invalid .catalog)
-- The row's `tbl_name` says `p` while the SQL indexes `q`.
#guard run .quick {} (setByte valid (qpRow + 7) 'p'.toUInt8) == .checked (.invalid .catalog)
-- `Q` differs from `q` only in ASCII case.
#guard run .full {} (setByte valid (qpRow + 7) 'Q'.toUInt8) == .checked .pass
-- SQL outside the whitelist (`CREATE INDEX qp ON q(P)`; stock would accept it).
#guard run .quick {} (setByte valid (find valid "ON q(p)" + 5) 'P'.toUInt8) ==
  .checked (.unsupported .schema)

/-! ## Column affinity and text values (stock files, unedited) -/

-- Text in the untyped column `x`, an integer in the INTEGER-affinity column `n`.
#guard run .quick {} text == .checked .pass
#guard run .full {} text == .checked .pass
-- `n` holds the TEXT `abc`. Stock accepts it (`abc` is not numeric); the
-- slice does not model numeric text, so it is unsupported.
#guard run .quick {} integerText == .checked (.unsupported .affinity)
-- In memory only: `abc` becomes `123`, numeric text that stock SQLite would
-- report ("TEXT value in t.n"). Also unsupported, never a pass.
def numericText : Bytes :=
  let at_ := find integerText "abc"
  setByte (setByte (setByte integerText at_ '1'.toUInt8) (at_ + 1) '2'.toUInt8) (at_ + 2) '3'.toUInt8
#guard find integerText "abc" != 0
#guard run .quick {} numericText == .checked (.unsupported .affinity)
#guard run .full {} numericText == .checked (.unsupported .affinity)
-- `x` holds the TEXT byte `0xff`, which is not UTF-8. The strict value reader
-- the previous decoder applied to the whole record rejects it, so the cell
-- used to decode as empty and the page as invalid. Now the cell keeps its
-- framing and only the value is undecoded.
/-- The six payload bytes of `raw-text.db`'s only row: the cell at page 2
offset 504 is a payload-length byte 6, a rowid byte 1, then this payload. -/
def rawTextPayload : Bytes := ⟨rawText.data.extract (512 + 504 + 2) (512 + 504 + 8)⟩
#guard rawTextPayload.data.toList == [4, 0, 1, 15, 5, 0xff]
#guard (Record.decode? .utf8 rawTextPayload).isNone
#guard (Record.parse? (File.View.ofBytes rawTextPayload)).isSome
#guard ((decode? rawText).bind (·.leaf? 2)).map (fun leaf => leaf.cells.map fun cell =>
    (cell.offset, cell.size, cell.fields)) == some [(504, 8, [some .null, some (.integer 5), none])]
#guard run .quick {} rawText == .checked (.unsupported .text)
#guard run .full {} rawText == .checked (.unsupported .text)
-- Physical corruption on the same page is still invalid: page 2's fragment
-- count says 1.
#guard run .quick {} (setByte rawText (512 + 7) 1) == .checked (.invalid (.page 2))

/-! ## Knobs -/

/-- A nonzero unallocated byte on page 2. -/
def dirty : Bytes := setByte valid (512 + 100) 7
#guard run .full {} dirty == .checked .pass
#guard run .full { unallocated := .zero } dirty == .checked (.invalid (.page 2))
#guard run .full {} (appendZeros valid 7) == .checked .pass
#guard run .full { trailing := .wholePages } (appendZeros valid 7) == .checked (.invalid .trailing)
#guard run .full { trailing := .wholePages } (appendZeros valid 512) == .checked .pass
#guard run .full { trailing := .exact } (appendZeros valid 512) == .checked (.invalid .trailing)

end Silmaril.Formats.Sqlite.Integrity.Fixtures.Files
