module

public import Silmaril.Elf.LeafBundle.Thms
public import Silmaril.Elf.LeafBundle.Dasl.Defs
public import Silmaril.X86.FramedLeaf.Thms
public import Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.Thms

/-! # Translated rows in the gcc `-O0` leaf bundle

The artifact, extents and bytes are those that the host reader of
`tools/sqlite-leaf-bundle/check.py` reports for the gcc `-O0` build of
`tools/sqlite-leaf-bundle/profile.json`. Here `sqlite3_threadsafe` is offered
as a framed register body, and `sqlite3_setlk_timeout`, `sqlite3Get4byte` and
`sqlite3Put4byte` as pinned spilled bodies. The buffer recipes still reject
the two buffer slices, as the ledger-pinned DASL checks assert.

The replayed fixture still abstains on every `-O0` row, because the SQLite
replay ledger pins that producer, profile and expected statuses. As in the
replay, the bundle check is relative to the supplied inventory. The `_in_file`
theorems additionally bind the translated rows' bytes to the pinned ELF.
-/

@[expose] public section

namespace Silmaril.Elf.LeafBundle.Framed.Checks

open Silmaril.X86
open Silmaril.X86.PureLeaf (evalRegisterOps)
open Silmaril.Elf.Staged.Reader

def sha : String := "0b067388f3f4f5c644dbebd9b832ec18b16fcfa0e857b0b7fa558fb3549bd4f4"

def artifact : Artifact := ⟨"gcc-O0", sha, .shared⟩

def threadsafeRow : RowDecl :=
  ⟨⟨"sqlite.threadsafe", .registers, .sysv64, .returnSlot⟩, "sqlite3_threadsafe"⟩
def getRow : RowDecl := ⟨⟨"sqlite.get4byte", .readBE32, .sysv64, .read4ThenReturn⟩, "sqlite3Get4byte"⟩
def putRow : RowDecl := ⟨⟨"sqlite.put4byte", .writeBE32, .sysv64, .write4ThenReturn⟩, "sqlite3Put4byte"⟩
def timeoutRow : RowDecl :=
  ⟨⟨"sqlite.setlk-timeout", .registers, .sysv64, .returnSlot⟩, "sqlite3_setlk_timeout"⟩

def plan : Manifest :=
  ⟨"sqlite-3.54.1-amd64-leaves", [threadsafeRow, getRow, putRow, timeoutRow], []⟩

def threadsafeSlice : Slice :=
  ⟨⟨sha, 26, 2874, 12, 958636, 958636, 11⟩, [85, 72, 137, 229, 184, 1, 0, 0, 0, 93, 195], false⟩
def getSlice : Slice :=
  ⟨⟨sha, 26, 296, 12, 129223, 129223, 24⟩,
    [85, 72, 137, 229, 72, 137, 125, 232, 72, 139, 69, 232, 139, 0, 137, 69, 252, 139, 69, 252,
      15, 200, 93, 195], false⟩
def putSlice : Slice :=
  ⟨⟨sha, 26, 297, 12, 129247, 129247, 31⟩,
    [85, 72, 137, 229, 72, 137, 125, 232, 137, 117, 228, 139, 69, 228, 15, 200, 137, 69, 252,
      139, 85, 252, 72, 139, 69, 232, 137, 16, 144, 93, 195], false⟩
def timeoutSlice : Slice :=
  ⟨⟨sha, 26, 2854, 12, 969155, 969155, 34⟩,
    [85, 72, 137, 229, 72, 137, 125, 248, 137, 117, 244, 137, 85, 240, 131, 125, 244, 255, 125, 7,
      184, 25, 0, 0, 0, 235, 5, 184, 0, 0, 0, 0, 93, 195], false⟩

def threadsafeReceipt : RowReceipt := ⟨"sqlite.threadsafe", "sqlite3_threadsafe", some threadsafeSlice⟩
def getReceipt : RowReceipt := ⟨"sqlite.get4byte", "sqlite3Get4byte", some getSlice⟩
def putReceipt : RowReceipt := ⟨"sqlite.put4byte", "sqlite3Put4byte", some putSlice⟩
def timeoutReceipt : RowReceipt :=
  ⟨"sqlite.setlk-timeout", "sqlite3_setlk_timeout", some timeoutSlice⟩

/-- `mov eax, 1` inside the standard frame. -/
def threadsafeBody : Body .registers := RegisterBody.framed [.move32 .eax 1]

def threadsafeOffer : OfferedRow :=
  ⟨threadsafeRow, threadsafeReceipt, .translated threadsafeSlice.extent threadsafeBody⟩
/-- The pinned spilled `sqlite3Get4byte` body with the get recipe's data path. -/
def getBody : Body .readBE32 := BufferBody.spilled (BufferLeaf.IR.recipe .get4)

/-- The pinned spilled `sqlite3Put4byte` body with the put recipe's data path. -/
def putBody : Body .writeBE32 := BufferBody.spilled (BufferLeaf.IR.recipe .put4)

def getOffer : OfferedRow := ⟨getRow, getReceipt, .translated getSlice.extent getBody⟩
def putOffer : OfferedRow := ⟨putRow, putReceipt, .translated putSlice.extent putBody⟩
/-- The pinned spilled `sqlite3_setlk_timeout` body. -/
def timeoutBody : Body .registers := RegisterBody.spilled .setlkTimeout

def timeoutOffer : OfferedRow :=
  ⟨timeoutRow, timeoutReceipt, .translated timeoutSlice.extent timeoutBody⟩

def build : Build := ⟨artifact, [threadsafeOffer, getOffer, putOffer, timeoutOffer]⟩

def inventory : List BuildReceipt :=
  [⟨artifact, [threadsafeReceipt, getReceipt, putReceipt, timeoutReceipt]⟩]

def bundle : Bundle := ⟨plan.name, [build]⟩

theorem reflected : bundle.check plan inventory = true := by decide +kernel

theorem syntactic : bundle.Valid plan inventory := Bundle.check_sound reflected

/-- The checked row carries the standard-frame contract. -/
theorem threadsafe_runtime : BodyRuntime .registers threadsafeSlice threadsafeBody :=
  @checkBody_runtime .registers threadsafeSlice threadsafeBody
    (Bundle.row_checked (build := build) (offer := threadsafeOffer) reflected
      (by simp [bundle]) (by simp [build])
      (show threadsafeOffer.Binds threadsafeSlice threadsafeSlice.extent threadsafeBody
        from ⟨rfl, rfl⟩)).2.2

/-- Every admitted call returns 1, restores RBP and writes only the frame slot. -/
theorem threadsafe_result :
    FramedLeaf.ResultCorrect threadsafeSlice.functionObject (fun _ => 1) :=
  FramedLeaf.Correct.result (ops := [.move32 .eax 1]) (result := fun _ => 1) threadsafe_runtime
    fun s => by simp [evalRegisterOps, PureLeaf.RegisterOp.eval, PureLeaf.WriteReg32.reg]

/-- The checked timeout row carries the pinned spill contract. -/
theorem timeout_runtime : BodyRuntime .registers timeoutSlice timeoutBody :=
  @checkBody_runtime .registers timeoutSlice timeoutBody
    (Bundle.row_checked (build := build) (offer := timeoutOffer) reflected
      (by simp [bundle]) (by simp [build])
      (show timeoutOffer.Binds timeoutSlice timeoutSlice.extent timeoutBody
        from ⟨rfl, rfl⟩)).2.2

/-- Every admitted call returns 25 when ESI is below -1 and 0 otherwise,
restores RBP and writes only its 24-byte frame. -/
theorem timeout_correct (entry : Word) : FramedLeaf.Spill.Correct .setlkTimeout entry :=
  timeout_runtime.2 entry

/-- The checked get row carries the pinned spill contract and the IR's endian effect. -/
theorem get4_runtime : BodyRuntime .readBE32 getSlice getBody :=
  @checkBody_runtime .readBE32 getSlice getBody
    (Bundle.row_checked (build := build) (offer := getOffer) reflected
      (by simp [bundle]) (by simp [build])
      (show getOffer.Binds getSlice getSlice.extent getBody from ⟨rfl, rfl⟩)).2.2

/-- Every admitted call returns the big-endian value of the four bytes at RDI,
restores RBP and writes only its 32-byte frame. -/
theorem get4_correct (entry : Word) : FramedLeaf.Spill.Correct .get4 entry :=
  get4_runtime.2.1 entry

/-- The checked put row carries the pinned spill contract and the IR's endian effect. -/
theorem put4_runtime : BodyRuntime .writeBE32 putSlice putBody :=
  @checkBody_runtime .writeBE32 putSlice putBody
    (Bundle.row_checked (build := build) (offer := putOffer) reflected
      (by simp [bundle]) (by simp [build])
      (show putOffer.Binds putSlice putSlice.extent putBody from ⟨rfl, rfl⟩)).2.2

/-- Every admitted call writes ESI big endian to the four bytes at RDI,
restores RBP and writes only its 36-byte frame and the destination. -/
theorem put4_correct (entry : Word) : FramedLeaf.Spill.Correct .put4 entry :=
  put4_runtime.2.1 entry

/-- The recipe form rejects the `-O0` buffer slices, and the spilled form needs
the rule's slice and recipe data path. -/
example : checkBody .readBE32 getSlice (BufferLeaf.IR.recipe .get4) = false := by decide +kernel
example : checkBody .writeBE32 putSlice (BufferLeaf.IR.recipe .put4) = false := by decide +kernel
example : checkBody .readBE32 getSlice (BufferBody.spilled BufferLeaf.IR.shiftOrGet) = false := by
  decide +kernel
example : checkBody .writeBE32 getSlice (BufferBody.spilled (BufferLeaf.IR.recipe .put4)) = false := by
  decide +kernel

/-- A DASL buffer entry accepts the spilled body only under the spilled layout. -/
example : Dasl.Entry.check ⟨getRow, getSlice, .bufferSpilled⟩ .buffer getBody = true := by
  decide +kernel
example : Dasl.Entry.check ⟨getRow, getSlice, .buffer⟩ .buffer getBody = false := by
  decide +kernel

/-- The row's bytes are the code at its address in the pinned `-O0` shared object. -/
theorem threadsafe_in_file :
    Silmaril.Elf.CodeAt
      Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O0.Unstripped.Libsqlite3So.F
      threadsafeSlice.extent.address threadsafeSlice.bytes :=
  Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.defaultO0Threadsafe_at

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O0.Unstripped.Libsqlite3So in
/-- The timeout row's bytes are the code at its address in the pinned `-O0`
shared object. -/
theorem timeout_in_file :
    Silmaril.Elf.CodeAt F timeoutSlice.extent.address timeoutSlice.bytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1) (by decide +kernel)
    (by decide +kernel)

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O0.Unstripped.Libsqlite3So in
/-- The get row's bytes are the code at its address in the pinned `-O0` shared object. -/
theorem get4_in_file : Silmaril.Elf.CodeAt F getSlice.extent.address getSlice.bytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1) (by decide +kernel)
    (by decide +kernel)

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O0.Unstripped.Libsqlite3So in
/-- The put row's bytes are the code at its address in the pinned `-O0` shared object. -/
theorem put4_in_file : Silmaril.Elf.CodeAt F putSlice.extent.address putSlice.bytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1) (by decide +kernel)
    (by decide +kernel)

end Silmaril.Elf.LeafBundle.Framed.Checks
