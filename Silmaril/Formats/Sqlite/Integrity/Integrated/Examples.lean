module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Integrity.Integrated.Thms
public import Silmaril.Formats.Sqlite.Integrity.Check.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.Integrated.Defs
public meta import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs

/-! # Integrated verdicts on stock files

The files in `data/` were written by SQLite 3.54.1, built from the vendored
amalgamation, through ordinary SQL only (generator and hashes in
`data/README.md`). Natively, `PRAGMA integrity_check` and `PRAGMA quick_check`
both return `ok` on every one of them.

* `integrated.db` (5 pages): table `t` over a two-level tree (interior root
  page 2 over leaves 4 and 5), table `u` in leaf 3. Its quick and full
  verdicts are **kernel-checked** below (`integrated_check_quick`,
  `integrated_check_full`).
* `deep.db` (80 pages): `t` over a three-level tree. Evaluated (`#guard`).
* `freelist.db` (6 pages): tables in pages 1–3 and a freelist of trunk 6 with
  leaves 4 and 5. Evaluated (`#guard`).
* `interior-freeblock.db`, `indexed.db`, `overflow.db`: one reason each to be
  outside the class. Each is `unsupported`, never `pass` or `invalid`.
* `../Tree/data/three-level.db`: a declared `TEXT` column, outside the
  interpretation's language, so `unsupported schema`.

**How the kernel verdict is obtained.** The kernel cannot evaluate `check`
itself: `Tree.walk?` decodes each leaf through `decodeLeaf?`, whose `let`-bound
cells the kernel re-evaluates for every byte it reads. So the extraction
`extract?` returns is recorded below as data (printed by `#eval`), and the
kernel checks the record against the bytes: `certifyShape` for everything but
the pages, and `pageAtOk` once per page (`Tree.PageAt`: `LeafAt` and
`Interior.NodeAt` against the page's bytes). `Extracted.of_certifyShape` turns
these into `Extracted`, and `quickFailure? … = none` into the verdict. The
record is untrusted: a wrong one fails to check. By `Extracted.unique` it is
also what `extract?` returns (`integrated_extract`).

The edits further down exist only in memory, as regression checks of the
verdict boundaries; they are never given to native SQLite. -/
namespace Silmaril.Formats.Sqlite.Integrity.Integrated.Examples

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Integrated
open Silmaril.Formats.Sqlite.Integrity.Tree (BTree TablePage)

def integrated : Bytes := ⟨include_bytes "data/integrated.db"⟩
def deep : Bytes := ⟨include_bytes "data/deep.db"⟩
def interiorFreeblock : Bytes := ⟨include_bytes "data/interior-freeblock.db"⟩
def indexed : Bytes := ⟨include_bytes "data/indexed.db"⟩
def overflow : Bytes := ⟨include_bytes "data/overflow.db"⟩
def freelist : Bytes := ⟨include_bytes "data/freelist.db"⟩
def threeLevel : Bytes := ⟨include_bytes "../Tree/data/three-level.db"⟩

def sqlT : String := "CREATE TABLE t(id INTEGER PRIMARY KEY,n INTEGER NOT NULL,x)"
def sqlU : String := "CREATE TABLE u(id INTEGER PRIMARY KEY,y)"
def sqlTn : String := "CREATE INDEX tn ON t(n)"

/-- What a schema reader makes of the fixtures' DDL: a whitelist of the exact
statements. `t(id, n, x)` has `id` as rowid alias and `n` INTEGER NOT NULL;
`u(id, y)` has `id` as rowid alias; `tn` indexes `t(n)`. Every other SQL text
(here `three-level.db`'s `v TEXT NOT NULL`) is outside the language. -/
def interp : Interpretation := fun sql =>
  if sql = sqlT then some (.table ⟨"t", 3, some 0, [1], [1], []⟩)
  else if sql = sqlU then some (.table ⟨"u", 2, some 0, [], [], []⟩)
  else if sql = sqlTn then some (.index ⟨"tn", "t", [1], false⟩)
  else none

/-! ## `integrated.db`: the recorded extraction -/

def leaf1 : Leaf :=
  ⟨.table, 0, 380, 0,
      [⟨436, 76, 74, (some 1), [(some (.text "table")), (some (.text "t")), (some (.text "t")), (some (.integer 2)), (some (.text "CREATE TABLE t(id INTEGER PRIMARY KEY,n INTEGER NOT NULL,x)"))]⟩, ⟨380, 56, 54, (some 2), [(some (.text "table")), (some (.text "u")), (some (.text "u")), (some (.integer 3)), (some (.text "CREATE TABLE u(id INTEGER PRIMARY KEY,y)"))]⟩],
      List.replicate 0 0, List.replicate 268 0⟩
def node2 : Interior.Node :=
  ⟨.table, 0, 507, 0, 5,
      [⟨507, 4, 512, .rowid 33⟩], List.replicate 0 0⟩
def leaf4 : Leaf :=
  ⟨.table, 0, 84, 0,
      [⟨499, 13, 11, (some 1), [(some .null), (some (.integer 3)), (some (.integer 1000000000007))]⟩, ⟨486, 13, 11, (some 2), [(some .null), (some (.integer 6)), (some (.integer 2000000000014))]⟩, ⟨473, 13, 11, (some 3), [(some .null), (some (.integer 9)), (some (.integer 3000000000021))]⟩, ⟨460, 13, 11, (some 4), [(some .null), (some (.integer 12)), (some (.integer 4000000000028))]⟩, ⟨448, 12, 10, (some 5), [(some .null), (some (.integer 0)), (some (.integer 5000000000035))]⟩, ⟨435, 13, 11, (some 6), [(some .null), (some (.integer 18)), (some (.integer 6000000000042))]⟩, ⟨422, 13, 11, (some 7), [(some .null), (some (.integer 21)), (some (.integer 7000000000049))]⟩, ⟨409, 13, 11, (some 8), [(some .null), (some (.integer 24)), (some (.integer 8000000000056))]⟩, ⟨396, 13, 11, (some 9), [(some .null), (some (.integer 27)), (some (.integer 9000000000063))]⟩, ⟨383, 13, 11, (some 10), [(some .null), (some (.integer 30)), (some (.integer 10000000000070))]⟩, ⟨370, 13, 11, (some 11), [(some .null), (some (.integer 33)), (some (.integer 11000000000077))]⟩, ⟨357, 13, 11, (some 12), [(some .null), (some (.integer 36)), (some (.integer 12000000000084))]⟩, ⟨344, 13, 11, (some 13), [(some .null), (some (.integer 39)), (some (.integer 13000000000091))]⟩, ⟨331, 13, 11, (some 14), [(some .null), (some (.integer 42)), (some (.integer 14000000000098))]⟩, ⟨318, 13, 11, (some 15), [(some .null), (some (.integer 45)), (some (.integer 15000000000105))]⟩, ⟨305, 13, 11, (some 16), [(some .null), (some (.integer 48)), (some (.integer 16000000000112))]⟩, ⟨292, 13, 11, (some 17), [(some .null), (some (.integer 51)), (some (.integer 17000000000119))]⟩, ⟨279, 13, 11, (some 18), [(some .null), (some (.integer 54)), (some (.integer 18000000000126))]⟩, ⟨266, 13, 11, (some 19), [(some .null), (some (.integer 57)), (some (.integer 19000000000133))]⟩, ⟨253, 13, 11, (some 20), [(some .null), (some (.integer 60)), (some (.integer 20000000000140))]⟩, ⟨240, 13, 11, (some 21), [(some .null), (some (.integer 63)), (some (.integer 21000000000147))]⟩, ⟨227, 13, 11, (some 22), [(some .null), (some (.integer 66)), (some (.integer 22000000000154))]⟩, ⟨214, 13, 11, (some 23), [(some .null), (some (.integer 69)), (some (.integer 23000000000161))]⟩, ⟨201, 13, 11, (some 24), [(some .null), (some (.integer 72)), (some (.integer 24000000000168))]⟩, ⟨188, 13, 11, (some 25), [(some .null), (some (.integer 75)), (some (.integer 25000000000175))]⟩, ⟨175, 13, 11, (some 26), [(some .null), (some (.integer 78)), (some (.integer 26000000000182))]⟩, ⟨162, 13, 11, (some 27), [(some .null), (some (.integer 81)), (some (.integer 27000000000189))]⟩, ⟨149, 13, 11, (some 28), [(some .null), (some (.integer 84)), (some (.integer 28000000000196))]⟩, ⟨136, 13, 11, (some 29), [(some .null), (some (.integer 87)), (some (.integer 29000000000203))]⟩, ⟨123, 13, 11, (some 30), [(some .null), (some (.integer 90)), (some (.integer 30000000000210))]⟩, ⟨110, 13, 11, (some 31), [(some .null), (some (.integer 93)), (some (.integer 31000000000217))]⟩, ⟨97, 13, 11, (some 32), [(some .null), (some (.integer 96)), (some (.integer 32000000000224))]⟩, ⟨84, 13, 11, (some 33), [(some .null), (some (.integer 99)), (some (.integer 33000000000231))]⟩],
      List.replicate 0 0, List.replicate 10 0⟩
def leaf5 : Leaf :=
  ⟨.table, 0, 421, 0,
      [⟨499, 13, 11, (some 34), [(some .null), (some (.integer 102)), (some (.integer 34000000000238))]⟩, ⟨486, 13, 11, (some 35), [(some .null), (some (.integer 105)), (some (.integer 35000000000245))]⟩, ⟨473, 13, 11, (some 36), [(some .null), (some (.integer 108)), (some (.integer 36000000000252))]⟩, ⟨460, 13, 11, (some 37), [(some .null), (some (.integer 111)), (some (.integer 37000000000259))]⟩, ⟨447, 13, 11, (some 38), [(some .null), (some (.integer 114)), (some (.integer 38000000000266))]⟩, ⟨434, 13, 11, (some 39), [(some .null), (some (.integer 117)), (some (.integer 39000000000273))]⟩, ⟨421, 13, 11, (some 40), [(some .null), (some (.integer 120)), (some (.integer 40000000000280))]⟩],
      List.replicate 0 0, List.replicate 399 0⟩
def leaf3 : Leaf :=
  ⟨.table, 0, 488, 0,
      [⟨502, 10, 8, (some 1), [(some .null), (some (.text "alpha"))]⟩, ⟨493, 9, 7, (some 2), [(some .null), (some (.text "beta"))]⟩, ⟨488, 5, 3, (some 3), [(some .null), (some .null)]⟩],
      List.replicate 0 0, List.replicate 474 0⟩
/-- The extraction `extract?` returns, recorded. -/
def recorded : Extraction where
  header := { pageSizeField := 512, writeVersion := 1, readVersion := 1, reserved := 0, changeCounter := 1, pageCount := 5, freelistTrunk := 0, freelistCount := 0, schemaFormat := 4, largestRoot := 0, encoding := 1, incrementalVacuum := 0, versionValidFor := 1 }
  frame := { header := { pageSize := 512, writeVersion := 1, readVersion := 1, reserved := 0, changeCounter := 1, rawPageCount := 5, freelistTrunk := 0, freelistCount := 0, schemaCookie := 2, schemaFormat := 4, cacheSize := 0, largestRoot := 0, encoding := Silmaril.Formats.Sqlite.File.TextEncoding.utf8, userVersion := 0, incrementalVacuum := false, applicationId := 0, versionValidFor := 1, sqliteVersion := 3054001 }, pageCount := 5 }
  freelist := ⟨[], []⟩
  schema := .leaf 1 leaf1
  tables := [.node 2 node2 [.leaf 4 leaf4, .leaf 5 leaf5], .leaf 3 leaf3]

/-! Each page against the file's bytes, one kernel check per page. -/

set_option maxRecDepth 100000 in
theorem page_1 : pageAtOk integrated recorded.header 1 (.leaf leaf1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem page_2 : pageAtOk integrated recorded.header 2 (.interior node2) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem page_3 : pageAtOk integrated recorded.header 3 (.leaf leaf3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem page_4 : pageAtOk integrated recorded.header 4 (.leaf leaf4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem page_5 : pageAtOk integrated recorded.header 5 (.leaf leaf5) = true := by decide +kernel

theorem recorded_nodes : recorded.trees.flatMap nodesOf =
    [(1, .leaf leaf1), (2, .interior node2), (4, .leaf leaf4), (5, .leaf leaf5),
      (3, .leaf leaf3)] := rfl

theorem recorded_pages : ∀ tree ∈ recorded.trees, ∀ entry ∈ nodesOf tree,
    pageAtOk integrated recorded.header entry.1 entry.2 = true := by
  intro tree htree entry hentry
  have hmem : entry ∈ recorded.trees.flatMap nodesOf := List.mem_flatMap.mpr ⟨tree, htree, hentry⟩
  rw [recorded_nodes] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  exacts [page_1, page_2, page_4, page_5, page_3]

set_option maxRecDepth 100000 in
theorem recorded_shape : certifyShape interp integrated recorded = true := by decide +kernel

theorem recorded_extracted : Extracted interp integrated recorded :=
  .of_certifyShape recorded_shape recorded_pages

set_option maxRecDepth 100000 in
theorem recorded_checks : quickFailure? interp recorded = none := by decide +kernel

/-! ## `integrated.db`: kernel-checked verdicts -/

/-- The stock file meets the quick specification. -/
theorem integrated_quickSpec : QuickSpec interp integrated :=
  ⟨recorded, recorded_extracted, (quickFailure?_eq_none_iff _ _).mp recorded_checks⟩

/-- The executable quick check passes the stock file's bytes. -/
theorem integrated_check_quick : check .quick interp integrated = .pass :=
  check_quick_of_extracted recorded_extracted recorded_checks

/-- The executable full check passes the stock file's bytes. -/
theorem integrated_check_full : check .full interp integrated = .pass := by
  rw [check_full_eq_quick]; exact integrated_check_quick

/-- The walk returns the recorded extraction. -/
theorem integrated_extract : extract? interp integrated = .ok recorded :=
  (extract?_eq_ok_iff _ _ _).mpr recorded_extracted

/-- Its ownership claims are classified `owned` by the landed classifier:
pages 1–5, each claimed once (`recorded_checks` decides `scan … = []`). -/
theorem integrated_claims : recorded.claims.pages = [1, 2, 4, 5, 3] := rfl

/-! ## Evaluated checks on the stock files -/

#guard check .quick interp integrated == .pass
#guard check .full interp integrated == .pass
#guard check .quick interp deep == .pass
#guard check .full interp deep == .pass
#guard (match extract? interp deep with
  | .ok e => (e.tables.map fun tree => (pagesOf tree).length, (rowsOf e.schema).length,
      e.tables.map fun tree => (rowsOf tree).length)
  | .error _ => ([], 0, [])) == ([78, 1], 2, [300, 1])
-- Trunk 6 lists leaves 4 and 5; the tables own pages 1–3.
#guard check .quick interp freelist == .pass
#guard check .full interp freelist == .pass
#guard (match extract? interp freelist with
  | .ok e => (e.freelist.trunks, e.freelist.leaves, e.claims.pages)
  | .error _ => ([], [], [])) == ([6], [4, 5], [6, 4, 5, 1, 2, 3])
-- Outside the class, one reason each: unsupported, never pass or invalid.
#guard check .full interp interiorFreeblock == .unsupported .interiorFreeblock
#guard check .full interp indexed == .unsupported .index
#guard check .full interp overflow == .unsupported (.tableTree 3)
#guard check .full interp threeLevel == .unsupported .schema
-- The landed leaf-only check is unchanged: it does not read interior pages.
#guard checkFile decode? .quick {} interp integrated == .checked (.unsupported .interiorPage)
#guard checkFile decode? .full {} interp deep == .checked (.unsupported .interiorPage)

/-! ## Edited copies of `integrated.db` -/

def setByte (file : Bytes) (offset : Nat) (byte : UInt8) : Bytes := ⟨file.data.set! offset byte⟩

/-- The file offset of the record-header serial type of `column` in the cell
of `leaf` (on page `page`) with rowid `rowid`: one-byte payload-length, rowid
and header-size varints precede the serial types. -/
def serialTypeAt (page : Nat) (leaf : Leaf) (rowid : Int64) (column : Nat) : Nat :=
  match leaf.cells.find? (·.rowid == some rowid) with
  | some cell => (page - 1) * 512 + cell.offset + 3 + column
  | none => 0

/-- Row 5 of `t` stores `n = 0` as serial type 8; type 0 makes it NULL. -/
def nullN : Bytes := setByte integrated (serialTypeAt 4 leaf4 5 1) 0
#guard integrated.data[serialTypeAt 4 leaf4 5 1]! == 8
#guard check .quick interp nullN == .invalid .notNull

/-- A sixth page that nothing references: the header says six pages. -/
def unusedPage : Bytes :=
  setByte ⟨integrated.data ++ ⟨Array.replicate 512 0⟩⟩ 31 6
#guard check .quick interp unusedPage == .invalid (.ownership [.neverUsed 6])

/-- `u`'s schema row says its name is `v`; its SQL still declares `u`. -/
def renamed : Bytes := setByte integrated (388 + 5) 118
#guard integrated.data[388]! == 116 && integrated.data[388 + 5]! == 117
#guard check .quick interp renamed == .invalid .agrees

/-- Page 2 reports one fragmented byte; its cells cover the content area. -/
def fragmented : Bytes := setByte integrated (512 + 7) 1
#guard check .quick interp fragmented == .invalid (.coverage 2)

/-- Page 2 claims a freeblock, which the class does not read. -/
def freeblock : Bytes := setByte integrated (512 + 2) 0x80
#guard check .quick interp freeblock == .unsupported .interiorFreeblock

/-- Page 2's left child is 0: `t` has no tree. Leaf 4 is then reached by no
tree, but the verdict is `unsupported`, not a "never used" `invalid`: no
ownership verdict is given on an incomplete extraction. -/
def noChild : Bytes := setByte integrated (512 + 507 + 3) 0
#guard integrated.data[512 + 507 + 3]! == 4
#guard check .quick interp noChild == .unsupported (.tableTree 2)

/-! ## Edited copies of `freelist.db` -/

/-- The header counts two freelist pages, but trunk 6 and its leaves 4 and 5
are three. The parser rejects the freelist, so the file is outside the class:
`unsupported`, where stock reports a wrong freelist size (`checkList`,
83555–83558). -/
def miscounted : Bytes := setByte freelist 39 2
#guard freelist.data[39]! == 3
#guard check .quick interp miscounted == .unsupported .freelist

/-- Trunk 6 lists page 2, the leaf of table `t`, instead of page 4. The
freelist still reads, so ownership sees page 2 claimed twice and page 4
claimed by nothing, as stock's "2nd reference" and "never used". -/
def sharedLeaf : Bytes := setByte freelist (5 * 512 + 8 + 3) 2
#guard freelist.data[5 * 512 + 8 + 3]! == 4
#guard check .quick interp sharedLeaf ==
  .invalid (.ownership [.secondReference 2, .neverUsed 4])

end Silmaril.Formats.Sqlite.Integrity.Integrated.Examples
