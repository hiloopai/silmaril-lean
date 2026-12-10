module

public import Silmaril.Machine.Ghidra.Varint.PCode
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

/-! # Bidirectional translator between Valgrind VEX IRSB and Ghidra raw p-code (`sqlite3VarintLen` profile)

Concrete AST-to-AST translation in both directions:
- `ghidraLengthInstrToVex` / `ghidraLengthToVex`:
    `List Varint.Instr → Except BridgeError (List Vex.Raw.Block)`
- `vexBlockToGhidraLength` / `vexToGhidraLength`:
    `List Vex.Raw.Block → Except BridgeError (List Varint.Instr)`

Neither translator reads original x86 machine bytes or re-disassembles code.
Both translators fail closed outside the stated register-only AMD64 domain
(register aliasing, eager/lazy flags, temporaries, endianness, PC/branch
targets, checked `RET` linkage, and unsupported ops/metadata).
-/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra

open Vex

inductive BridgeError where
  | emptyProgram
  | duplicatePC (pc : Nat)
  | pcOverflow (pc : Nat)
  | badMark (addr len delta : Nat)
  | nonContiguousMarks (expected actual : Nat)
  | nonContiguousBranch (fallthrough taken next : Nat)
  | indirectNext
  | nonFinalExit
  | badExit (jumpKind : String) (ipOffset : Nat)
  | badRet
  | unsupportedStackWrite
  | unsupportedRipAccess
  | unsupportedGuestOffset (offset width : Nat)
  | unsupportedFlagOp (ccOp : Nat)
  | unsupportedCondCode (cond : Nat)
  | danglingLazyFlags
  | misusedCCNdep
  | unsupportedCCall (callee : String) (retWidth arity : Nat)
  | unsupportedEndian
  | unsupportedMemoryOp
  | unsupportedOp (name : String) (arity : Nat)
  | dynamicShiftUnsupported
  | unboundedShift (width : Nat)
  | targetHitsInternalRet (pc : Nat)
  | overlappingInstruction (pc1 pc2 : Nat)
  | nonFlatIR
  | stmtBeforeFirstMark
  | badPacketMarks
  | badConst (width value : Nat)
  | badWidth (width : Nat)
  | typeMismatch (expected actual : Nat)
  | undeclaredTemp (id : Nat)
  | undefinedTemp (id : Nat)
  | redefinedTemp (id : Nat)
  | unalignedTemp (offset bytes : Nat)
  | badOperand
  | nonBooleanFlagWrite
  | opaqueNode (tag : String)
  deriving DecidableEq, Repr

/-! ## Shared bit-width helpers -/

def bytesToBits (bytes : Nat) : Except BridgeError Nat :=
  match bytes with
  | 1 => .ok 8
  | 4 => .ok 32
  | 8 => .ok 64
  | n => .error (.badWidth (8 * n))

def bitsToBytes (bits : Nat) : Except BridgeError Nat :=
  match bits with
  | 1 => .ok 1
  | 8 => .ok 1
  | 32 => .ok 4
  | 64 => .ok 8
  | w => .error (.badWidth w)

def opForWidth (prefixStr : String) (bits : Nat) : Except BridgeError String :=
  match bits with
  | 8 => .ok (prefixStr ++ "8")
  | 32 => .ok (prefixStr ++ "32")
  | 64 => .ok (prefixStr ++ "64")
  | w => .error (.badWidth w)

/-! ## Direction 1: Ghidra `Varint.PCode` → Valgrind VEX `Raw.Block` -/

namespace GhidraToVex

/-- Builder state for emitting one VEX `Raw.Block` with monotonic SSA temporaries.
Invariant: `types.length = nextTmp`, and every emitted `wrTmp id` has `id < nextTmp`. -/
structure Emit where
  types : List Nat := []
  stmts : List Raw.Stmt := []
  tempMap : List (Nat × Nat × Nat × Bool) := []  -- (ghidraOffset, bytes, vexTmpId, isBool01)
  flagsDirty : Bool := false
  curCF : Nat := 0
  curPF : Nat := 0
  curZF : Nat := 0
  curSF : Nat := 0
  curOF : Nat := 0
  deriving Repr

def Emit.nextTmp (e : Emit) : Nat := e.types.length

def Emit.freshTmp (e : Emit) (w : Nat) (expr : Raw.Expr) : Nat × Emit :=
  let id := e.types.length
  (id, { e with types := e.types ++ [w], stmts := e.stmts ++ [.wrTmp id expr] })

def Emit.putStmt (e : Emit) (offset : Nat) (expr : Raw.Expr) : Emit :=
  { e with stmts := e.stmts ++ [.put offset expr] }

def Emit.addStmt (e : Emit) (s : Raw.Stmt) : Emit :=
  { e with stmts := e.stmts ++ [s] }

/-- Emit an architectural flag read via `amd64g_calculate_condition`, yielding an 8-bit `0`/`1` tmp. -/
def Emit.readArchFlag (e : Emit) (cond : Nat) : Nat × Emit :=
  let (tOp, e) := e.freshTmp 64 (.get Vex.offCCOp 64)
  let (tD1, e) := e.freshTmp 64 (.get Vex.offCCDep1 64)
  let (tD2, e) := e.freshTmp 64 (.get Vex.offCCDep2 64)
  let (tNd, e) := e.freshTmp 64 (.get Vex.offCCNdep 64)
  let (t64, e) := e.freshTmp 64
    (.ccall "amd64g_calculate_condition" 64 [.const 64 cond, .tmp tOp, .tmp tD1, .tmp tD2, .tmp tNd])
  e.freshTmp 8 (.op "Iop_64to8" [.tmp t64])

/-- Snapshot all 5 architectural flags into local SSA temps before the first flag write. -/
def Emit.ensureFlagsLoaded (e : Emit) : Emit :=
  if e.flagsDirty then e
  else
    let (cf, e) := e.readArchFlag Vex.condB
    let (pf, e) := e.readArchFlag Vex.condP
    let (zf, e) := e.readArchFlag Vex.condZ
    let (sf, e) := e.readArchFlag Vex.condS
    let (of_, e) := e.readArchFlag Vex.condO
    { e with flagsDirty := true, curCF := cf, curPF := pf, curZF := zf, curSF := sf, curOF := of_ }

/-- Pack a 1-bit flag temporary into bit `shift` of a 64-bit word. -/
def Emit.packFlagBit (e : Emit) (flagTmp shift : Nat) : Nat × Emit :=
  let (w64, e) := e.freshTmp 64 (.op "Iop_8Uto64" [.tmp flagTmp])
  let (b1, e) := e.freshTmp 64 (.op "Iop_And64" [.tmp w64, .const 64 1])
  if shift == 0 then (b1, e)
  else e.freshTmp 64 (.op "Iop_Shl64" [.tmp b1, .const 8 shift])

/-- Pack local flag temps into `AMD64G_CC_OP_COPY` (`cc_op = 0`, `cc_dep1 = rflags`) if modified. -/
def Emit.flushFlags (e : Emit) : Emit :=
  if !e.flagsDirty then e
  else
    let (bCF, e) := e.packFlagBit e.curCF 0
    let (bPF, e) := e.packFlagBit e.curPF 2
    let (bZF, e) := e.packFlagBit e.curZF 6
    let (bSF, e) := e.packFlagBit e.curSF 7
    let (bOF, e) := e.packFlagBit e.curOF 11
    let (m1, e) := e.freshTmp 64 (.op "Iop_Or64" [.tmp bCF, .tmp bPF])
    let (m2, e) := e.freshTmp 64 (.op "Iop_Or64" [.tmp m1, .tmp bZF])
    let (m3, e) := e.freshTmp 64 (.op "Iop_Or64" [.tmp m2, .tmp bSF])
    let (m4, e) := e.freshTmp 64 (.op "Iop_Or64" [.tmp m3, .tmp bOF])
    let e := e.putStmt Vex.offCCOp (.const 64 Vex.ccOpCopy)
    let e := e.putStmt Vex.offCCDep1 (.tmp m4)
    { e with flagsDirty := false }

/-- Read a flag: from local SSA temp if flags were materialized, else via `amd64g_calculate_condition`. -/
def Emit.readFlag (e : Emit) (cond : Nat) (getCur : Emit → Nat) : Nat × Emit :=
  if e.flagsDirty then (getCur e, e)
  else e.readArchFlag cond

/-- Emit SWAR 64-bit popcount (`BitVec.cpop`), returning an 8-bit VEX temp. -/
def Emit.swarPopcount (e : Emit) (inBits tmpId : Nat) : Except BridgeError (Nat × Emit) := do
  let (x0, e) ← match inBits with
    | 8 => pure (e.freshTmp 64 (.op "Iop_8Uto64" [.tmp tmpId]))
    | 32 => pure (e.freshTmp 64 (.op "Iop_32Uto64" [.tmp tmpId]))
    | 64 => pure (tmpId, e)
    | w => throw (.badWidth w)
  let (s1, e) := e.freshTmp 64 (.op "Iop_Shr64" [.tmp x0, .const 8 1])
  let (m1, e) := e.freshTmp 64 (.op "Iop_And64" [.tmp s1, .const 64 0x5555555555555555])
  let (x1, e) := e.freshTmp 64 (.op "Iop_Sub64" [.tmp x0, .tmp m1])
  let (a2, e) := e.freshTmp 64 (.op "Iop_And64" [.tmp x1, .const 64 0x3333333333333333])
  let (s2, e) := e.freshTmp 64 (.op "Iop_Shr64" [.tmp x1, .const 8 2])
  let (b2, e) := e.freshTmp 64 (.op "Iop_And64" [.tmp s2, .const 64 0x3333333333333333])
  let (x2, e) := e.freshTmp 64 (.op "Iop_Add64" [.tmp a2, .tmp b2])
  let (s3, e) := e.freshTmp 64 (.op "Iop_Shr64" [.tmp x2, .const 8 4])
  let (a3, e) := e.freshTmp 64 (.op "Iop_Add64" [.tmp x2, .tmp s3])
  let (x3, e) := e.freshTmp 64 (.op "Iop_And64" [.tmp a3, .const 64 0x0f0f0f0f0f0f0f0f])
  let (p4, e) := e.freshTmp 64 (.op "Iop_Mul64" [.tmp x3, .const 64 0x0101010101010101])
  let (x4, e) := e.freshTmp 64 (.op "Iop_Shr64" [.tmp p4, .const 8 56])
  return e.freshTmp 8 (.op "Iop_64to8" [.tmp x4])

/-- Emit a safe Ghidra shift (`if b < w then a op b else 0`) with masked shift count for LibVEX. -/
def Emit.emitShift (e : Emit) (opPrefix : String) (aBits aTmp bBits bTmp : Nat) :
    Except BridgeError (Nat × Emit) := do
  let opName ← opForWidth opPrefix aBits
  let (inRange, b8, e) ← match bBits with
    | 8 =>
      let (b32, e) := e.freshTmp 32 (.op "Iop_8Uto32" [.tmp bTmp])
      let (lt, e) := e.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp b32, .const 32 aBits])
      pure (lt, bTmp, e)
    | 32 =>
      let (lt, e) := e.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp bTmp, .const 32 aBits])
      let (lo, e) := e.freshTmp 8 (.op "Iop_32to8" [.tmp bTmp])
      pure (lt, lo, e)
    | 64 =>
      let (lt, e) := e.freshTmp 1 (.op "Iop_CmpLT64U" [.tmp bTmp, .const 64 aBits])
      let (lo, e) := e.freshTmp 8 (.op "Iop_64to8" [.tmp bTmp])
      pure (lt, lo, e)
    | w => throw (.badWidth w)
  let (amt, e) := e.freshTmp 8 (.op "Iop_And8" [.tmp b8, .const 8 (aBits - 1)])
  let (shifted, e) := e.freshTmp aBits (.op opName [.tmp aTmp, .tmp amt])
  return e.freshTmp aBits (.ite (.tmp inRange) (.tmp shifted) (.const aBits 0))

/-- Emit unsigned/signed comparisons returning an 8-bit `0`/`1` temp. -/
def Emit.emitCmp (e : Emit) (kind : String) (bits aTmp bTmp : Nat) :
    Except BridgeError (Nat × Emit) := do
  let (c1, e) ← match kind, bits with
    | "EQ", 8 => pure (e.freshTmp 1 (.op "Iop_CmpEQ8" [.tmp aTmp, .tmp bTmp]))
    | "EQ", 32 => pure (e.freshTmp 1 (.op "Iop_CmpEQ32" [.tmp aTmp, .tmp bTmp]))
    | "EQ", 64 => pure (e.freshTmp 1 (.op "Iop_CmpEQ64" [.tmp aTmp, .tmp bTmp]))
    | "NE", 8 => pure (e.freshTmp 1 (.op "Iop_CmpNE8" [.tmp aTmp, .tmp bTmp]))
    | "NE", 32 => pure (e.freshTmp 1 (.op "Iop_CmpNE32" [.tmp aTmp, .tmp bTmp]))
    | "NE", 64 => pure (e.freshTmp 1 (.op "Iop_CmpNE64" [.tmp aTmp, .tmp bTmp]))
    | "LTU", 8 =>
      let (a32, e) := e.freshTmp 32 (.op "Iop_8Uto32" [.tmp aTmp])
      let (b32, e) := e.freshTmp 32 (.op "Iop_8Uto32" [.tmp bTmp])
      pure (e.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp a32, .tmp b32]))
    | "LTU", 32 => pure (e.freshTmp 1 (.op "Iop_CmpLT32U" [.tmp aTmp, .tmp bTmp]))
    | "LTU", 64 => pure (e.freshTmp 1 (.op "Iop_CmpLT64U" [.tmp aTmp, .tmp bTmp]))
    | "LTS", 8 =>
      let (a32, e) := e.freshTmp 32 (.op "Iop_8Sto32" [.tmp aTmp])
      let (b32, e) := e.freshTmp 32 (.op "Iop_8Sto32" [.tmp bTmp])
      pure (e.freshTmp 1 (.op "Iop_CmpLT32S" [.tmp a32, .tmp b32]))
    | "LTS", 32 => pure (e.freshTmp 1 (.op "Iop_CmpLT32S" [.tmp aTmp, .tmp bTmp]))
    | "LTS", 64 => pure (e.freshTmp 1 (.op "Iop_CmpLT64S" [.tmp aTmp, .tmp bTmp]))
    | _, w => throw (.badWidth w)
  return e.freshTmp 8 (.op "Iop_1Uto8" [.tmp c1])

/-- Emit unsigned add carry `a + b ≥ 2^w ↔ (a + b) mod 2^w < a` as 8-bit `0`/`1`. -/
def Emit.emitCarry (e : Emit) (bits aTmp bTmp : Nat) : Except BridgeError (Nat × Emit) := do
  let addOp ← opForWidth "Iop_Add" bits
  let (sum, e) := e.freshTmp bits (.op addOp [.tmp aTmp, .tmp bTmp])
  e.emitCmp "LTU" bits sum aTmp

/-- Emit signed add overflow `(((a ^ s) & (b ^ s)) >> (w-1)) & 1` as 8-bit `0`/`1`. -/
def Emit.emitSCarry (e : Emit) (bits aTmp bTmp : Nat) : Except BridgeError (Nat × Emit) := do
  let addOp ← opForWidth "Iop_Add" bits
  let xorOp ← opForWidth "Iop_Xor" bits
  let andOp ← opForWidth "Iop_And" bits
  let shrOp ← opForWidth "Iop_Shr" bits
  let (sum, e) := e.freshTmp bits (.op addOp [.tmp aTmp, .tmp bTmp])
  let (x1, e) := e.freshTmp bits (.op xorOp [.tmp aTmp, .tmp sum])
  let (x2, e) := e.freshTmp bits (.op xorOp [.tmp bTmp, .tmp sum])
  let (ov, e) := e.freshTmp bits (.op andOp [.tmp x1, .tmp x2])
  let (bit, e) := e.freshTmp bits (.op shrOp [.tmp ov, .const 8 (bits - 1)])
  match bits with
  | 8 => pure (bit, e)
  | 32 => pure (e.freshTmp 8 (.op "Iop_32to8" [.tmp bit]))
  | 64 => pure (e.freshTmp 8 (.op "Iop_64to8" [.tmp bit]))
  | w => throw (.badWidth w)

/-- Emit signed sub borrow `(((a ^ b) & (a ^ d)) >> (w-1)) & 1` as 8-bit `0`/`1`. -/
def Emit.emitSBorrow (e : Emit) (bits aTmp bTmp : Nat) : Except BridgeError (Nat × Emit) := do
  let subOp ← opForWidth "Iop_Sub" bits
  let xorOp ← opForWidth "Iop_Xor" bits
  let andOp ← opForWidth "Iop_And" bits
  let shrOp ← opForWidth "Iop_Shr" bits
  let (diff, e) := e.freshTmp bits (.op subOp [.tmp aTmp, .tmp bTmp])
  let (x1, e) := e.freshTmp bits (.op xorOp [.tmp aTmp, .tmp bTmp])
  let (x2, e) := e.freshTmp bits (.op xorOp [.tmp aTmp, .tmp diff])
  let (ov, e) := e.freshTmp bits (.op andOp [.tmp x1, .tmp x2])
  let (bit, e) := e.freshTmp bits (.op shrOp [.tmp ov, .const 8 (bits - 1)])
  match bits with
  | 8 => pure (bit, e)
  | 32 => pure (e.freshTmp 8 (.op "Iop_32to8" [.tmp bit]))
  | 64 => pure (e.freshTmp 8 (.op "Iop_64to8" [.tmp bit]))
  | w => throw (.badWidth w)

/-- Emit low-32 write preserving high 32 bits (`replaceLow32`) on a 64-bit guest register. -/
def Emit.putLow32 (e : Emit) (offset valTmp : Nat) : Emit :=
  let (old, e) := e.freshTmp 64 (.get offset 64)
  let (hi, e) := e.freshTmp 64 (.op "Iop_And64" [.tmp old, .const 64 0xffffffff00000000])
  let (lo, e) := e.freshTmp 64 (.op "Iop_32Uto64" [.tmp valTmp])
  let (merged, e) := e.freshTmp 64 (.op "Iop_Or64" [.tmp hi, .tmp lo])
  e.putStmt offset (.tmp merged)

/-- Emit the canonical checked LibVEX `RET` IRSB block for a Ghidra `RETURN` packet. -/
def emitRetBlock (pc size : Nat) : Raw.Block where
  address := pc
  types := [64, 64, 64, 64]
  statements := [
    .mark pc size 0,
    .wrTmp 0 (.get Vex.offRSP 64),
    .wrTmp 1 (.load .le 64 (.tmp 0)),
    .wrTmp 2 (.op "Iop_Add64" [.tmp 0, .const 64 8]),
    .put Vex.offRSP (.tmp 2),
    .wrTmp 3 (.op "Iop_Sub64" [.tmp 2, .const 64 128]),
    .abiHint (.tmp 3) 128 (.tmp 1)
  ]
  next := .tmp 1
  jumpKind := "Ijk_Ret"
  ipOffset := Vex.offRIP

def readLengthVarnode (e : Emit) : Varint.Varnode → Except BridgeError (Nat × Nat × Bool × Emit)
  | .RDI => let (t, e) := e.freshTmp 64 (.get Vex.offRDI 64); .ok (64, t, false, e)
  | .RAX => let (t, e) := e.freshTmp 64 (.get Vex.offRAX 64); .ok (64, t, false, e)
  | .EAX =>
    let (t64, e) := e.freshTmp 64 (.get Vex.offRAX 64)
    let (t32, e) := e.freshTmp 32 (.op "Iop_64to32" [.tmp t64])
    .ok (32, t32, false, e)
  | .CF => let (t, e) := e.readFlag Vex.condB (·.curCF); .ok (8, t, true, e)
  | .PF => let (t, e) := e.readFlag Vex.condP (·.curPF); .ok (8, t, true, e)
  | .ZF => let (t, e) := e.readFlag Vex.condZ (·.curZF); .ok (8, t, true, e)
  | .SF => let (t, e) := e.readFlag Vex.condS (·.curSF); .ok (8, t, true, e)
  | .OF => let (t, e) := e.readFlag Vex.condO (·.curOF); .ok (8, t, true, e)
  | .k n v => do
    let bits ← bytesToBits n
    unless v < bitMod bits do throw (.badConst bits v)
    let (t, e) := e.freshTmp bits (.const bits v)
    return (bits, t, bits == 8 && v < 2, e)
  | .u off n => do
    let bits ← bytesToBits n
    let some (_, sz, tid, isB) := e.tempMap.find? (·.1 == off) | throw (.undefinedTemp off)
    unless sz == n do throw (.typeMismatch bits (8 * sz))
    return (bits, tid, isB, e)
  | .RSP => .error .unsupportedStackWrite
  | .RIP => .error .unsupportedRipAccess

def writeLengthVarnode (e : Emit) (dst : Varint.Varnode) (bits valTmp : Nat) (isBool : Bool) :
    Except BridgeError Emit :=
  match dst with
  | .RDI =>
    if bits == 64 then .ok (e.putStmt Vex.offRDI (.tmp valTmp))
    else .error (.typeMismatch 64 bits)
  | .RAX =>
    if bits == 64 then .ok (e.putStmt Vex.offRAX (.tmp valTmp))
    else .error (.typeMismatch 64 bits)
  | .EAX =>
    if bits == 32 then .ok (e.putLow32 Vex.offRAX valTmp)
    else .error (.typeMismatch 32 bits)
  | .CF =>
    if bits != 8 then .error (.typeMismatch 8 bits)
    else if !isBool then .error .nonBooleanFlagWrite
    else let e := e.ensureFlagsLoaded; .ok { e with curCF := valTmp }
  | .PF =>
    if bits != 8 then .error (.typeMismatch 8 bits)
    else if !isBool then .error .nonBooleanFlagWrite
    else let e := e.ensureFlagsLoaded; .ok { e with curPF := valTmp }
  | .ZF =>
    if bits != 8 then .error (.typeMismatch 8 bits)
    else if !isBool then .error .nonBooleanFlagWrite
    else let e := e.ensureFlagsLoaded; .ok { e with curZF := valTmp }
  | .SF =>
    if bits != 8 then .error (.typeMismatch 8 bits)
    else if !isBool then .error .nonBooleanFlagWrite
    else let e := e.ensureFlagsLoaded; .ok { e with curSF := valTmp }
  | .OF =>
    if bits != 8 then .error (.typeMismatch 8 bits)
    else if !isBool then .error .nonBooleanFlagWrite
    else let e := e.ensureFlagsLoaded; .ok { e with curOF := valTmp }
  | .u off n => do
    unless off % 8 == 0 && (n == 1 || n == 4 || n == 8) do
      throw (.unalignedTemp off n)
    let expectedBits ← bytesToBits n
    unless bits == expectedBits do throw (.typeMismatch expectedBits bits)
    return { e with tempMap := (off, n, valTmp, isBool) :: e.tempMap }
  | .k .. => .error .badOperand
  | .RSP => .error .unsupportedStackWrite
  | .RIP => .error .unsupportedRipAccess

def emitLengthUnary (e : Emit) (op : Varint.Unary) (dst a : Varint.Varnode) :
    Except BridgeError Emit := do
  unless op.widths dst.size a.size do throw (.typeMismatch (8 * dst.size) (8 * a.size))
  let dstBits ← bytesToBits dst.size
  let (aBits, aTmp, aBool, e) ← readLengthVarnode e a
  let (resTmp, resBool, e) ← match op with
    | .COPY => pure (aTmp, aBool, e)
    | .INT_ZEXT =>
      match aBits, dstBits with
      | 8, 32 => let (t, e) := e.freshTmp 32 (.op "Iop_8Uto32" [.tmp aTmp]); pure (t, false, e)
      | 8, 64 => let (t, e) := e.freshTmp 64 (.op "Iop_8Uto64" [.tmp aTmp]); pure (t, false, e)
      | 32, 64 => let (t, e) := e.freshTmp 64 (.op "Iop_32Uto64" [.tmp aTmp]); pure (t, false, e)
      | _, _ => throw (.typeMismatch dstBits aBits)
    | .BOOL_NEGATE =>
      let (t, e) := e.freshTmp 8 (.op "Iop_Xor8" [.tmp aTmp, .const 8 1])
      pure (t, aBool, e)
    | .POPCOUNT =>
      let (t, e) ← e.swarPopcount aBits aTmp
      pure (t, false, e)
  writeLengthVarnode e dst dstBits resTmp resBool

def emitLengthBinary (e : Emit) (op : Varint.Binary) (dst a b : Varint.Varnode) :
    Except BridgeError Emit := do
  unless op.widths dst.size a.size b.size do throw (.typeMismatch (8 * dst.size) (8 * a.size))
  let dstBits ← bytesToBits dst.size
  let (aBits, aTmp, aBool, e) ← readLengthVarnode e a
  let (bBits, bTmp, bBool, e) ← readLengthVarnode e b
  let (resTmp, resBool, e) ← match op with
    | .INT_ADD =>
      let name ← opForWidth "Iop_Add" aBits
      let (t, e) := e.freshTmp aBits (.op name [.tmp aTmp, .tmp bTmp]); pure (t, false, e)
    | .INT_SUB =>
      let name ← opForWidth "Iop_Sub" aBits
      let (t, e) := e.freshTmp aBits (.op name [.tmp aTmp, .tmp bTmp]); pure (t, false, e)
    | .INT_MULT =>
      let name ← opForWidth "Iop_Mul" aBits
      let (t, e) := e.freshTmp aBits (.op name [.tmp aTmp, .tmp bTmp]); pure (t, false, e)
    | .INT_AND =>
      let name ← opForWidth "Iop_And" aBits
      let (t, e) := e.freshTmp aBits (.op name [.tmp aTmp, .tmp bTmp])
      pure (t, aBits == 8 && (aBool || bBool), e)
    | .INT_OR =>
      let name ← opForWidth "Iop_Or" aBits
      let (t, e) := e.freshTmp aBits (.op name [.tmp aTmp, .tmp bTmp])
      pure (t, aBits == 8 && aBool && bBool, e)
    | .INT_RIGHT =>
      let (t, e) ← e.emitShift "Iop_Shr" aBits aTmp bBits bTmp
      pure (t, false, e)
    | .INT_EQUAL => let (t, e) ← e.emitCmp "EQ" aBits aTmp bTmp; pure (t, true, e)
    | .INT_NOTEQUAL => let (t, e) ← e.emitCmp "NE" aBits aTmp bTmp; pure (t, true, e)
    | .INT_SLESS => let (t, e) ← e.emitCmp "LTS" aBits aTmp bTmp; pure (t, true, e)
    | .INT_CARRY => let (t, e) ← e.emitCarry aBits aTmp bTmp; pure (t, true, e)
    | .INT_SCARRY => let (t, e) ← e.emitSCarry aBits aTmp bTmp; pure (t, true, e)
  writeLengthVarnode e dst dstBits resTmp resBool

def emitLengthOps (fallthrough : Nat) : List Varint.Op → Emit → Except BridgeError Emit
  | [], e => .ok e.flushFlags
  | .unary op dst a :: rest, e => do
    let e ← emitLengthUnary e op dst a
    emitLengthOps fallthrough rest e
  | .binary op dst a b :: rest, e => do
    let e ← emitLengthBinary e op dst a b
    emitLengthOps fallthrough rest e
  | [.CBRANCH target cond], e => do
    unless cond.size == 1 do throw (.typeMismatch 8 (8 * cond.size))
    unless target < bitMod 64 do throw (.pcOverflow target)
    let (_, cTmp, _, e) ← readLengthVarnode e cond
    let e := e.flushFlags
    let (g1, e) := e.freshTmp 1 (.op "Iop_CmpNE8" [.tmp cTmp, .const 8 0])
    return e.addStmt (.exit (.tmp g1) target "Ijk_Boring" Vex.offRIP)
  | .CBRANCH .. :: _, _ => .error .nonFinalExit
  | .LOAD_RAM .. :: _, _ => .error .unsupportedMemoryOp
  | .RETURN .. :: _, _ => .error .badRet

end GhidraToVex

/-- True variable-length x86 instruction mark `(pc, len)` with `1 ≤ len ≤ 15`. -/
structure MarkSpan where
  pc : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Executable block-level P-code packet produced by `vexToGhidraLengthPackets`.
Explicitly distinct from a single-instruction x86 image (`List Varint.Instr`):
carries the exact original contiguous `MarkSpan` boundaries of the source VEX
IRSB (body marks plus optional terminal `RET` mark) together with the executable
`Varint.Instr` group(s) so reverse translation preserves true instruction marks
without inventing synthetic 15-byte chunks. -/
structure LengthBlockPacket where
  entry : Nat
  bodyMarks : List MarkSpan
  retMark? : Option MarkSpan := none
  instrs : List Varint.Instr
  deriving DecidableEq, Repr

/-- Flatten a block-level packet program to its executable `Varint.Instr` list. -/
def lengthPacketsToInstrs (ps : List LengthBlockPacket) : List Varint.Instr :=
  (ps.map (·.instrs)).flatten

/-- Emit exact `IMark(m.pc, m.len, 0)` statements from preserved `MarkSpan`s. -/
def emitMarkSpans (ms : List MarkSpan) : List Raw.Stmt :=
  ms.map fun m => .mark m.pc m.len 0

/-- Validate a non-empty contiguous list of `MarkSpan`s starting at `startAddr`,
returning their total byte length. -/
def checkMarkSpans (startAddr : Nat) (ms : List MarkSpan) : Except BridgeError Nat := do
  if ms.isEmpty then throw .badPacketMarks
  let rec go (expected total : Nat) : List MarkSpan → Except BridgeError Nat
    | [] => .ok total
    | m :: rest => do
      if m.len == 0 || m.len > 15 then throw (.badMark m.pc m.len 0)
      if m.pc != expected then throw (.nonContiguousMarks expected m.pc)
      if m.pc + m.len ≥ bitMod 64 then throw (.pcOverflow (m.pc + m.len))
      go (expected + m.len) (total + m.len) rest
  go startAddr 0 ms

/-- Append the checked 7-statement LibVEX `RET` suffix at `(retPc, retLen)` using
4 fresh 64-bit SSA temporaries, returning `(tRet, updatedEmit)`. -/
def GhidraToVex.Emit.appendRetSuffix (e : GhidraToVex.Emit) (retPc retLen : Nat) :
    Nat × GhidraToVex.Emit :=
  let e := e.addStmt (.mark retPc retLen 0)
  let (tRsp, e) := e.freshTmp 64 (.get Vex.offRSP 64)
  let (tRet, e) := e.freshTmp 64 (.load .le 64 (.tmp tRsp))
  let (tNewRsp, e) := e.freshTmp 64 (.op "Iop_Add64" [.tmp tRsp, .const 64 8])
  let e := e.putStmt Vex.offRSP (.tmp tNewRsp)
  let (tRed, e) := e.freshTmp 64 (.op "Iop_Sub64" [.tmp tNewRsp, .const 64 128])
  let e := e.addStmt (.abiHint (.tmp tRed) 128 (.tmp tRet))
  (tRet, e)

/-- **UNCHECKED / INTERNAL**: Translate a single raw x86-instruction `Varint.Instr`
(`1 ≤ size ≤ 15`) into a flat Valgrind VEX `Raw.Block` with its exact single
`IMark(i.pc, i.size, 0)`. Does NOT perform whole-program duplicate-entry or
overlapping-span validation; callers must use `ghidraLengthToVex` for validated
whole-program conversion. Rejects `size = 0` and `size > 15` (multi-instruction block
packets must use `ghidraLengthPacketsToVex` with explicit `MarkSpan`s). -/
def ghidraLengthInstrToVex (i : Varint.Instr) : Except BridgeError Raw.Block := do
  if i.size == 0 || i.size > 15 then throw (.badMark i.pc i.size 0)
  let fallthrough := i.pc + i.size
  if fallthrough ≥ bitMod 64 then throw (.pcOverflow fallthrough)
  match i.ops with
  | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
    return GhidraToVex.emitRetBlock i.pc i.size
  | _ =>
    let e0 : GhidraToVex.Emit := { stmts := [.mark i.pc i.size 0] }
    let e ← GhidraToVex.emitLengthOps fallthrough i.ops e0
    return {
      address := i.pc
      types := e.types
      statements := e.stmts
      next := .const 64 fallthrough
      jumpKind := "Ijk_Boring"
      ipOffset := Vex.offRIP
    }

/-- **UNCHECKED / INTERNAL**: Translate a single `LengthBlockPacket` back into a flat
Valgrind VEX `Raw.Block`, preserving its exact original variable-length `MarkSpan`s.
Does NOT perform whole-program duplicate-entry, overlapping-span, or split-RET
internal-PC disjointness validation (a standalone packet can target its own `retMark?`);
callers must use `ghidraLengthPacketsToVex` for validated whole-program conversion.
Note: whole-program packet emission places `IMark`s at packet/body boundaries rather than
interleaving per-instruction `IMark`s between lowered p-code ops, and conservatively
rejects dead `BRANCH`/`RETURN` fallthroughs that collide with an internal `retMark?`. -/
def ghidraLengthPacketToVex (p : LengthBlockPacket) : Except BridgeError Raw.Block := do
  let bodyLen ← checkMarkSpans p.entry p.bodyMarks
  let bodyEnd := p.entry + bodyLen
  if bodyEnd ≥ bitMod 64 then throw (.pcOverflow bodyEnd)
  match p.retMark?, p.instrs with
  | none, [i] =>
    unless i.pc == p.entry && i.size == bodyLen do throw .badPacketMarks
    match i.ops with
    | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
      unless p.bodyMarks == [⟨i.pc, i.size⟩] do throw .badPacketMarks
      return GhidraToVex.emitRetBlock i.pc i.size
    | _ =>
      let e0 : GhidraToVex.Emit := { stmts := emitMarkSpans p.bodyMarks }
      let e ← GhidraToVex.emitLengthOps bodyEnd i.ops e0
      return {
        address := p.entry
        types := e.types
        statements := e.stmts
        next := .const 64 bodyEnd
        jumpKind := "Ijk_Boring"
        ipOffset := Vex.offRIP
      }
  | some rm, [iBody, iRet] =>
    if rm.len == 0 || rm.len > 15 then throw (.badMark rm.pc rm.len 0)
    if rm.pc != bodyEnd then throw (.nonContiguousMarks bodyEnd rm.pc)
    if rm.pc + rm.len ≥ bitMod 64 then throw (.pcOverflow (rm.pc + rm.len))
    unless iBody.pc == p.entry && iBody.size == bodyLen do throw .badPacketMarks
    unless iRet.pc == rm.pc && iRet.size == rm.len &&
      iRet.ops == [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] do
      throw .badPacketMarks
    let e0 : GhidraToVex.Emit := { stmts := emitMarkSpans p.bodyMarks }
    let e ← GhidraToVex.emitLengthOps rm.pc iBody.ops e0
    let (tRet, e) := e.appendRetSuffix rm.pc rm.len
    return {
      address := p.entry
      types := e.types
      statements := e.stmts
      next := .tmp tRet
      jumpKind := "Ijk_Ret"
      ipOffset := Vex.offRIP
    }
  | _, _ => throw .badPacketMarks

def checkDistinctNat : List Nat → Except BridgeError Unit
  | [] => .ok ()
  | x :: xs =>
    if xs.contains x then .error (.duplicatePC x) else checkDistinctNat xs

/-- Reject overlapping half-open instruction spans `[pc, pc + size)` in a raw
single-instruction x86 image. -/
def checkNonOverlappingSpans : List (Nat × Nat) → Except BridgeError Unit
  | [] => .ok ()
  | (pc, sz) :: rest => do
    for (pc2, sz2) in rest do
      if pc < pc2 + sz2 && pc2 < pc + sz then
        throw (.overlappingInstruction pc pc2)
    checkNonOverlappingSpans rest

/-- Translate a raw single-instruction Ghidra `Varint.Instr` program into a list of flat
VEX `Raw.Block`s. Fails closed on duplicate PCs, sizes outside `1..15`, or overlapping spans. -/
def ghidraLengthToVex (prog : List Varint.Instr) : Except BridgeError (List Raw.Block) := do
  if prog.isEmpty then throw .emptyProgram
  checkDistinctNat (prog.map (·.pc))
  checkNonOverlappingSpans (prog.map fun i => (i.pc, i.size))
  prog.mapM ghidraLengthInstrToVex

/-- Collect all explicit `.CBRANCH` targets in a `Varint.Op` list. -/
def lengthOpTargets (ops : List Varint.Op) : List Nat :=
  ops.filterMap fun op => match op with | .CBRANCH target _ => some target | _ => none

/-- Fail closed if any `t ∈ targets` belongs to `forbidden`. -/
def checkTargetsDisjoint (forbidden : List Nat) : List Nat → Except BridgeError Unit
  | [] => .ok ()
  | t :: rest =>
    if forbidden.contains t then .error (.targetHitsInternalRet t)
    else checkTargetsDisjoint forbidden rest

/-- Fail closed if any packet's `.CBRANCH` targets or non-RET fallthroughs hit `forbidden`. -/
def checkPacketTargetsDisjoint (forbidden : List Nat) : List LengthBlockPacket → Except BridgeError Unit
  | [] => .ok ()
  | p :: rest => do
    checkTargetsDisjoint forbidden ((p.instrs.map fun i => lengthOpTargets i.ops).flatten)
    if p.retMark?.isNone then
      checkTargetsDisjoint forbidden (p.instrs.map fun i => i.pc + i.size)
    checkPacketTargetsDisjoint forbidden rest

/-- Translate a block-level `LengthBlockPacket` program into flat VEX `Raw.Block`s,
preserving each packet's exact variable-length x86 instruction marks.
Rejects empty programs, duplicate packet entries, duplicate flattened PCs, and any
explicit branch/fallthrough or entry `0` targeting an internal split-RET PC. -/
def ghidraLengthPacketsToVex (ps : List LengthBlockPacket) : Except BridgeError (List Raw.Block) := do
  if ps.isEmpty then throw .emptyProgram
  checkDistinctNat (ps.map (·.entry))
  let flat := lengthPacketsToInstrs ps
  checkDistinctNat (flat.map (·.pc))
  let internalRetPcs := ps.filterMap fun p => p.retMark?.map (·.pc)
  if internalRetPcs.contains 0 then throw (.targetHitsInternalRet 0)
  checkPacketTargetsDisjoint internalRetPcs ps
  ps.mapM ghidraLengthPacketToVex

/-! ## Direction 2: Valgrind VEX `Raw.Block` → Ghidra `Varint.PCode` -/

namespace VexToGhidra

/-- Value binding for a VEX SSA temporary during translation into Ghidra p-code.
`boundLt = some k` records a statically proven strict upper bound `val < k` (e.g., from a
literal or masked `Iop_And*` expression) used to validate dynamic shift counts fail-closed.
`ccNdep` tracks raw `GET:I64(cc_ndep)` solely as a guarded marker for `amd64g_calculate_condition`. -/
inductive TmpBinding where
  | val (vexBits : Nat) (ghidraOff : Nat) (boundLt : Option Nat := none)
  | ccOpReg
  | ccDep1Reg
  | ccDep2Reg
  | ccNdepReg
  | staleCCReg
  deriving DecidableEq, Repr

/-- Invalidate captured lazy-flag temp markers when architectural flags are updated. -/
def invalidateCCMarkers (tmps : List (Nat × TmpBinding)) : List (Nat × TmpBinding) :=
  tmps.map fun (id, b) =>
    match b with
    | .ccOpReg | .ccDep1Reg | .ccDep2Reg => (id, .staleCCReg)
    | other => (id, other)

/-- Pending VEX lazy-flag update (`PUT(cc_op)`, `PUT(cc_dep1)`, `PUT(cc_dep2)`). -/
structure PendingCC where
  op : Option Nat := none
  dep1 : Option Nat := none
  dep2 : Option Nat := none
  deriving DecidableEq, Repr

def PendingCC.isEmpty (p : PendingCC) : Bool :=
  p.op.isNone && p.dep1.isNone && p.dep2.isNone

structure EmitL where
  nextU : Nat := 0x1000
  ops : List Varint.Op := []
  tmps : List (Nat × TmpBinding) := []
  pending : PendingCC := {}
  deriving Repr

def EmitL.freshU (e : EmitL) (bytes : Nat) : Varint.Varnode × EmitL :=
  let off := e.nextU
  (.u off bytes, { e with nextU := off + 8 })

def EmitL.addOp (e : EmitL) (op : Varint.Op) : EmitL :=
  { e with ops := e.ops ++ [op] }

def EmitL.addOps (e : EmitL) (xs : List Varint.Op) : EmitL :=
  { e with ops := e.ops ++ xs }

/-- Emit `dst := a ^^^ b` using `(a | b) - (a & b)` in `Varint.PCode`. -/
def EmitL.emitXor (e : EmitL) (bytes : Nat) (a b : Varint.Varnode) :
    Varint.Varnode × EmitL :=
  let (uOr, e) := e.freshU bytes
  let (uAnd, e) := e.freshU bytes
  let (uRes, e) := e.freshU bytes
  let e := e.addOps [
    .binary .INT_OR uOr a b,
    .binary .INT_AND uAnd a b,
    .binary .INT_SUB uRes uOr uAnd
  ]
  (uRes, e)

/-- Emit `dst := (a <u b ? 1 : 0)` (1-byte) using `INT_CARRY b ((2^(8*bytes)-1) - a)`. -/
def EmitL.emitLtU (e : EmitL) (bytes : Nat) (a b : Varint.Varnode) :
    Varint.Varnode × EmitL :=
  let maxVal := Varint.modulus bytes - 1
  let (uNotA, e) := e.freshU bytes
  let (uRes, e) := e.freshU 1
  let e := e.addOps [
    .binary .INT_SUB uNotA (.k bytes maxVal) a,
    .binary .INT_CARRY uRes b uNotA
  ]
  (uRes, e)

/-- Emit 64→32 truncation via save/restore of `RAX`/`EAX` aliasing (zero net side effect on `RAX`). -/
def EmitL.emitTrunc64to32 (e : EmitL) (src64 : Varint.Varnode) : Varint.Varnode × EmitL :=
  let (uSave, e) := e.freshU 8
  let (uLo, e) := e.freshU 4
  let e := e.addOps [
    .unary .COPY uSave .RAX,
    .unary .COPY .RAX src64,
    .unary .COPY uLo .EAX,
    .unary .COPY .RAX uSave
  ]
  (uLo, e)

/-- Emit 64→8 truncation by extracting bits 0..7 in pure `Varint.PCode` without touching registers. -/
def EmitL.emitTrunc64to8 (e : EmitL) (src64 : Varint.Varnode) : Varint.Varnode × EmitL :=
  let step (acc : Varint.Varnode × EmitL) (bit : Nat) : Varint.Varnode × EmitL :=
    let (cur, em) := acc
    let p := 2 ^ bit
    let (uMask, em) := em.freshU 8
    let (uBit, em) := em.freshU 1
    let (uTerm, em) := em.freshU 1
    let (uNext, em) := em.freshU 1
    let em := em.addOps [
      .binary .INT_AND uMask src64 (.k 8 p),
      .binary .INT_NOTEQUAL uBit uMask (.k 8 0),
      .binary .INT_MULT uTerm uBit (.k 1 p),
      .binary .INT_OR uNext cur uTerm
    ]
    (uNext, em)
  let (u0, e) := e.freshU 1
  let e := e.addOp (.unary .COPY u0 (.k 1 0))
  (List.range 8).foldl step (u0, e)

/-- Emit `ITE(cond1, tVal, fVal)` branchlessly via `mask = 0 - zext(cond)`. -/
def EmitL.emitIte (e : EmitL) (bytes : Nat) (cond1 tVal fVal : Varint.Varnode) :
    Varint.Varnode × EmitL :=
  let (cW, e) :=
    if bytes == 1 then (cond1, e)
    else
      let (u, e) := e.freshU bytes
      (u, e.addOp (.unary .INT_ZEXT u cond1))
  let maxVal := Varint.modulus bytes - 1
  let (uMask, e) := e.freshU bytes
  let (uNotMask, e) := e.freshU bytes
  let (uT, e) := e.freshU bytes
  let (uF, e) := e.freshU bytes
  let (uRes, e) := e.freshU bytes
  let e := e.addOps [
    .binary .INT_SUB uMask (.k bytes 0) cW,
    .binary .INT_SUB uNotMask (.k bytes maxVal) uMask,
    .binary .INT_AND uT tVal uMask,
    .binary .INT_AND uF fVal uNotMask,
    .binary .INT_OR uRes uT uF
  ]
  (uRes, e)

/-- Emit Ghidra `PF` (even parity of low 8 bits of an 8-byte value) into `dst1`. -/
def EmitL.emitParity8 (e : EmitL) (src8 : Varint.Varnode) (dst1 : Varint.Varnode) : EmitL :=
  let (uLow, e) := e.freshU 8
  let (uPop, e) := e.freshU 1
  let (uBit, e) := e.freshU 1
  e.addOps [
    .binary .INT_AND uLow src8 (.k 8 255),
    .unary .POPCOUNT uPop uLow,
    .binary .INT_AND uBit uPop (.k 1 1),
    .binary .INT_EQUAL dst1 uBit (.k 1 0)
  ]

/-- Emit a single bit test `(src64 & (1 << bit)) != 0` into `dst1`. -/
def EmitL.emitBitTest (e : EmitL) (src64 : Varint.Varnode) (bit : Nat) (dst1 : Varint.Varnode) : EmitL :=
  let (uMask, e) := e.freshU 8
  e.addOps [
    .binary .INT_AND uMask src64 (.k 8 (2 ^ bit)),
    .binary .INT_NOTEQUAL dst1 uMask (.k 8 0)
  ]

/-- Commit a supported VEX lazy-flag update into Ghidra's eager `.CF/.PF/.ZF/.SF/.OF` registers. -/
def EmitL.commitFlags (e : EmitL) (opCode : Nat) (uDep1 : Varint.Varnode)
    (uDep2? : Option Varint.Varnode) : Except BridgeError EmitL := do
  if opCode == Vex.ccOpCopy then
    let e := e.emitBitTest uDep1 0 .CF
    let e := e.emitBitTest uDep1 2 .PF
    let e := e.emitBitTest uDep1 6 .ZF
    let e := e.emitBitTest uDep1 7 .SF
    let e := e.emitBitTest uDep1 11 .OF
    return { e with pending := {} }
  else if opCode == Vex.ccOpShrQ then
    let some uDep2 := uDep2? | throw .danglingLazyFlags
    let e := e.emitBitTest uDep2 0 .CF
    let e := e.emitParity8 uDep1 .PF
    let e := e.addOp (.binary .INT_EQUAL .ZF uDep1 (.k 8 0))
    let e := e.addOp (.binary .INT_SLESS .SF uDep1 (.k 8 0))
    let (uS1, e) := e.freshU 1
    let (uS2, e) := e.freshU 1
    let e := e.addOps [
      .binary .INT_SLESS uS1 uDep1 (.k 8 0),
      .binary .INT_SLESS uS2 uDep2 (.k 8 0),
      .binary .INT_NOTEQUAL .OF uS1 uS2
    ]
    return { e with pending := {} }
  else
    throw (.unsupportedFlagOp opCode)

/-- Emit condition evaluation from current Ghidra eager flags, returning an 8-byte `0`/`1` temp. -/
def EmitL.emitArchCond (e : EmitL) (cond : Nat) : Except BridgeError (Varint.Varnode × EmitL) := do
  let emit1 (flag : Varint.Varnode) (neg : Bool) : Varint.Varnode × EmitL :=
    let (u1, e1) :=
      if neg then
        let (u, e') := e.freshU 1
        (u, e'.addOp (.unary .BOOL_NEGATE u flag))
      else (flag, e)
    let (u8, e2) := e1.freshU 8
    (u8, e2.addOp (.unary .INT_ZEXT u8 u1))
  if cond == Vex.condO then .ok (emit1 .OF false)
  else if cond == Vex.condNO then .ok (emit1 .OF true)
  else if cond == Vex.condB then .ok (emit1 .CF false)
  else if cond == Vex.condNB then .ok (emit1 .CF true)
  else if cond == Vex.condZ then .ok (emit1 .ZF false)
  else if cond == Vex.condNZ then .ok (emit1 .ZF true)
  else if cond == Vex.condS then .ok (emit1 .SF false)
  else if cond == Vex.condNS then .ok (emit1 .SF true)
  else if cond == Vex.condP then .ok (emit1 .PF false)
  else if cond == Vex.condNP then .ok (emit1 .PF true)
  else if cond == Vex.condBE then
    let (uOr, e) := e.freshU 1
    let (u8, e) := e.freshU 8
    let e := e.addOps [.binary .INT_OR uOr .CF .ZF, .unary .INT_ZEXT u8 uOr]
    .ok (u8, e)
  else if cond == Vex.condNBE then
    let (uOr, e) := e.freshU 1
    let (uNeg, e) := e.freshU 1
    let (u8, e) := e.freshU 8
    let e := e.addOps [
      .binary .INT_OR uOr .CF .ZF,
      .unary .BOOL_NEGATE uNeg uOr,
      .unary .INT_ZEXT u8 uNeg
    ]
    .ok (u8, e)
  else
    .error (.unsupportedCondCode cond)

/-- Emit condition evaluation for a constant VEX `cc_op` lazy thunk directly from `uDep1, uDep2`. -/
def EmitL.emitLazyCond (e : EmitL) (cond opCode : Nat) (uDep1 uDep2 : Varint.Varnode) :
    Except BridgeError (Varint.Varnode × EmitL) := do
  -- Evaluate the exact 5 flags into fresh 1-byte temps (never clobbering architectural flags!).
  let (fCF, fPF, fZF, fSF, fOF, e) ←
    if opCode == Vex.ccOpCopy then
      let (cf, e) := e.freshU 1; let e := e.emitBitTest uDep1 0 cf
      let (pf, e) := e.freshU 1; let e := e.emitBitTest uDep1 2 pf
      let (zf, e) := e.freshU 1; let e := e.emitBitTest uDep1 6 zf
      let (sf, e) := e.freshU 1; let e := e.emitBitTest uDep1 7 sf
      let (of_, e) := e.freshU 1; let e := e.emitBitTest uDep1 11 of_
      pure (cf, pf, zf, sf, of_, e)
    else if opCode == Vex.ccOpShrQ then
      let (cf, e) := e.freshU 1; let e := e.emitBitTest uDep2 0 cf
      let (pf, e) := e.freshU 1; let e := e.emitParity8 uDep1 pf
      let (zf, e) := e.freshU 1; let e := e.addOp (.binary .INT_EQUAL zf uDep1 (.k 8 0))
      let (sf, e) := e.freshU 1; let e := e.addOp (.binary .INT_SLESS sf uDep1 (.k 8 0))
      let (s1, e) := e.freshU 1
      let (s2, e) := e.freshU 1
      let (of_, e) := e.freshU 1
      let e := e.addOps [
        .binary .INT_SLESS s1 uDep1 (.k 8 0),
        .binary .INT_SLESS s2 uDep2 (.k 8 0),
        .binary .INT_NOTEQUAL of_ s1 s2
      ]
      pure (cf, pf, zf, sf, of_, e)
    else
      throw (.unsupportedFlagOp opCode)
  let pick (f : Varint.Varnode) (neg : Bool) : Varint.Varnode × EmitL :=
    let (u1, e1) :=
      if neg then
        let (u, e') := e.freshU 1
        (u, e'.addOp (.unary .BOOL_NEGATE u f))
      else (f, e)
    let (u8, e2) := e1.freshU 8
    (u8, e2.addOp (.unary .INT_ZEXT u8 u1))
  if cond == Vex.condO then .ok (pick fOF false)
  else if cond == Vex.condNO then .ok (pick fOF true)
  else if cond == Vex.condB then .ok (pick fCF false)
  else if cond == Vex.condNB then .ok (pick fCF true)
  else if cond == Vex.condZ then .ok (pick fZF false)
  else if cond == Vex.condNZ then .ok (pick fZF true)
  else if cond == Vex.condS then .ok (pick fSF false)
  else if cond == Vex.condNS then .ok (pick fSF true)
  else if cond == Vex.condP then .ok (pick fPF false)
  else if cond == Vex.condNP then .ok (pick fPF true)
  else if cond == Vex.condBE then
    let (uOr, e) := e.freshU 1
    let (u8, e) := e.freshU 8
    let e := e.addOps [.binary .INT_OR uOr fCF fZF, .unary .INT_ZEXT u8 uOr]
    .ok (u8, e)
  else if cond == Vex.condNBE then
    let (uOr, e) := e.freshU 1
    let (uNeg, e) := e.freshU 1
    let (u8, e) := e.freshU 8
    let e := e.addOps [.binary .INT_OR uOr fCF fZF, .unary .BOOL_NEGATE uNeg uOr, .unary .INT_ZEXT u8 uNeg]
    .ok (u8, e)
  else
    .error (.unsupportedCondCode cond)

def isCCRegMarker (e : EmitL) (expectedOff : Nat) (expectedMarker : TmpBinding) : Raw.Expr → Bool
  | .get off 64 => off == expectedOff
  | .tmp id =>
    match e.tmps.find? (·.1 == id) with
    | some (_, b) => b == expectedMarker
    | none => false
  | _ => false

def isConstVal (e : Raw.Expr) (expectedW : Nat) : Option Nat :=
  match e with
  | .const w v => if w == expectedW && v < bitMod w then some v else none
  | _ => none

/-- Statically sound strict upper bound `some k` (guaranteeing any runtime evaluation yields
`< k`) for validating dynamic shift counts fail-closed. Returns `none` whenever no bound
is established. -/
def provedUpperBound (tmps : List (Nat × TmpBinding)) : Raw.Expr → Option Nat
  | .const w v => if Vex.validWidth w && v < bitMod w then some (v + 1) else none
  | .tmp id =>
    match tmps.find? (·.1 == id) with
    | some (_, .val _ _ (some k)) => some k
    | _ => none
  | .op "Iop_And8" [a, b] =>
    if let some m := isConstVal b 8 then some (m + 1)
    else if let some m := isConstVal a 8 then some (m + 1)
    else none
  | .op "Iop_And32" [a, b] =>
    if let some m := isConstVal b 32 then some (m + 1)
    else if let some m := isConstVal a 32 then some (m + 1)
    else none
  | .op "Iop_And64" [a, b] =>
    if let some m := isConstVal b 64 then some (m + 1)
    else if let some m := isConstVal a 64 then some (m + 1)
    else none
  | .op "Iop_1Uto8" [_] | .op "Iop_1Uto32" [_] | .op "Iop_1Uto64" [_] => some 2
  | .op "Iop_64to8" [x] | .op "Iop_32to8" [x] =>
    match provedUpperBound tmps x with
    | some k => if k ≤ 256 then some k else none
    | none => none
  | .ite _ t f =>
    match provedUpperBound tmps t, provedUpperBound tmps f with
    | some kt, some kf => some (max kt kf)
    | _, _ => none
  | _ => none

/-! ### Strict flat LibVEX IRSB structural checks -/

def isAtom : Raw.Expr → Bool
  | .const _ _ | .tmp _ => true
  | _ => false

def isFlatWrRhs : Raw.Expr → Bool
  | .const _ _ | .get _ _ | .tmp _ => true
  | .op _ args => args.all isAtom
  | .load _ _ addr => isAtom addr
  | .ite c t f => isAtom c && isAtom t && isAtom f
  | .ccall _ _ args => args.all isAtom
  | .«opaque» _ _ => false

def isFlatStmt : Raw.Stmt → Bool
  | .mark .. => true
  | .wrTmp _ rhs => isFlatWrRhs rhs
  | .put _ rhs => isAtom rhs
  | .store _ a v => isAtom a && isAtom v
  | .exit g _ _ _ => isAtom g
  | .abiHint b _ n => isAtom b && isAtom n
  | .«opaque» _ _ => false

def checkValidTypes : List Nat → Except BridgeError Unit
  | [] => .ok ()
  | w :: rest =>
    if Vex.validWidth w then checkValidTypes rest else .error (.badWidth w)

/-- Strict LibVEX `IMark` check: requires statements to begin with `.mark startAddr len 0`
(rejecting statements before the first mark), checks every mark is contiguous with
`delta = 0`, `1 ≤ len ≤ 15`, no 64-bit overflow, and returns `(marks, totalLen)`. -/
def checkMarksStrict (startAddr : Nat) (stmts : List Raw.Stmt) :
    Except BridgeError (List MarkSpan × Nat) := do
  match stmts with
  | .mark addr len delta :: rest =>
    if delta != 0 || len == 0 || len > 15 then throw (.badMark addr len delta)
    if addr != startAddr then throw (.nonContiguousMarks startAddr addr)
    if addr + len ≥ bitMod 64 then throw (.pcOverflow (addr + len))
    let rec go (total : Nat) (acc : List MarkSpan) :
        List Raw.Stmt → Except BridgeError (List MarkSpan × Nat)
      | [] => .ok (acc.reverse, total)
      | .mark a l d :: tl => do
        if d != 0 || l == 0 || l > 15 then throw (.badMark a l d)
        if a != startAddr + total then throw (.nonContiguousMarks (startAddr + total) a)
        if a + l ≥ bitMod 64 then throw (.pcOverflow (a + l))
        go (total + l) (⟨a, l⟩ :: acc) tl
      | _ :: tl => go total acc tl
    go len [⟨addr, len⟩] rest
  | [] => throw (.badMark startAddr 0 0)
  | _ :: _ => throw .stmtBeforeFirstMark

/-- Check strict flat LibVEX well-formedness for a single block (valid types incl. unused,
leading contiguous marks, flat statements, atomic `next`). -/
def checkFlatVexBlock (b : Raw.Block) : Except BridgeError (List MarkSpan × Nat) := do
  checkValidTypes b.types
  unless isAtom b.next do throw .nonFlatIR
  unless b.statements.all isFlatStmt do throw .nonFlatIR
  checkMarksStrict b.address b.statements

mutual

/-- Translate a VEX expression into `Varint.PCode` ops, returning `(vexBits, varnode, emitState)`. -/
def lowerExprL (e : EmitL) : Raw.Expr → Except BridgeError (Nat × Varint.Varnode × EmitL)
  | .const w v => do
    unless Vex.validWidth w do throw (.badWidth w)
    unless v < bitMod w do throw (.badConst w v)
    let bytes ← bitsToBytes w
    return (w, .k bytes v, e)
  | .get offset w => do
    if offset == Vex.offRIP then throw .unsupportedRipAccess
    if offset == Vex.offRDI && w == 64 then
      let (u, e) := e.freshU 8
      return (64, u, e.addOp (.unary .COPY u .RDI))
    else if offset == Vex.offRAX && w == 64 then
      let (u, e) := e.freshU 8
      return (64, u, e.addOp (.unary .COPY u .RAX))
    else if offset == Vex.offRAX && w == 32 then
      let (u, e) := e.freshU 4
      return (32, u, e.addOp (.unary .COPY u .EAX))
    else
      throw (.unsupportedGuestOffset offset w)
  | .tmp id => do
    let some (_, b) := e.tmps.find? (·.1 == id) | throw (.undefinedTemp id)
    match b with
    | .val w off _ =>
      let bytes ← bitsToBytes w
      return (w, .u off bytes, e)
    | .ccNdepReg => throw .misusedCCNdep
    | .ccOpReg | .ccDep1Reg | .ccDep2Reg | .staleCCReg => throw .danglingLazyFlags
  | .op name args => lowerOpL e name args
  | .load endian _ _ =>
    if endian != .le then .error .unsupportedEndian else .error .unsupportedMemoryOp
  | .ite condExpr tExpr fExpr => do
    let (cw, cV, e) ← lowerExprL e condExpr
    unless cw == 1 do throw (.typeMismatch 1 cw)
    let (tw, tV, e) ← lowerExprL e tExpr
    let (fw, fV, e) ← lowerExprL e fExpr
    unless tw == fw do throw (.typeMismatch tw fw)
    let bytes ← bitsToBytes tw
    let (res, e) := e.emitIte bytes cV tV fV
    return (tw, res, e)
  | .ccall callee retWidth args => do
    unless callee == "amd64g_calculate_condition" && retWidth == 64 do
      throw (.unsupportedCCall callee retWidth args.length)
    match args with
    | [condE, opE, d1E, d2E, ndE] => do
      let some cond := isConstVal condE 64 | throw (.unsupportedCCall callee retWidth 5)
      if isCCRegMarker e Vex.offCCOp .ccOpReg opE &&
         isCCRegMarker e Vex.offCCDep1 .ccDep1Reg d1E &&
         isCCRegMarker e Vex.offCCDep2 .ccDep2Reg d2E &&
         isCCRegMarker e Vex.offCCNdep .ccNdepReg ndE then
        unless e.pending.isEmpty do throw .danglingLazyFlags
        let (u8, e) ← e.emitArchCond cond
        return (64, u8, e)
      else if let some opCode := isConstVal opE 64 then
        unless isCCRegMarker e Vex.offCCNdep .ccNdepReg ndE do throw .misusedCCNdep
        let (w1, u1, e) ← lowerExprL e d1E
        unless w1 == 64 do throw (.typeMismatch 64 w1)
        let (w2, u2, e) ← lowerExprL e d2E
        unless w2 == 64 do throw (.typeMismatch 64 w2)
        let (u8, e) ← e.emitLazyCond cond opCode u1 u2
        return (64, u8, e)
      else
        throw (.unsupportedCCall callee retWidth 5)
    | _ => throw (.unsupportedCCall callee retWidth args.length)
  | .opaque tag _ => .error (.opaqueNode tag)

def lowerOpL (e : EmitL) (name : String) (args : List Raw.Expr) :
    Except BridgeError (Nat × Varint.Varnode × EmitL) :=
  match name, args with
  | "Iop_1Uto8", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 1 do throw (.typeMismatch 1 w)
    return (8, v, e)
  | "Iop_1Uto32", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 1 do throw (.typeMismatch 1 w)
    let (u, e) := e.freshU 4
    return (32, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_1Uto64", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 1 do throw (.typeMismatch 1 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_8Uto32", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 8 do throw (.typeMismatch 8 w)
    let (u, e) := e.freshU 4
    return (32, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_8Uto64", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 8 do throw (.typeMismatch 8 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_32Uto64", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 32 do throw (.typeMismatch 32 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_64to32", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (u, e) := e.emitTrunc64to32 v
    return (32, u, e)
  | "Iop_64to8", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (u, e) := e.emitTrunc64to8 v
    return (8, u, e)
  | "Iop_32to8", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 32 do throw (.typeMismatch 32 w)
    let (u8, e) := e.freshU 8
    let e := e.addOp (.unary .INT_ZEXT u8 v)
    let (u1, e) := e.emitTrunc64to8 u8
    return (8, u1, e)
  | "Iop_64to1", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (uBit, e) := e.freshU 8
    let (uRes, e) := e.freshU 1
    let e := e.addOps [
      .binary .INT_AND uBit v (.k 8 1),
      .binary .INT_NOTEQUAL uRes uBit (.k 8 0)
    ]
    return (1, uRes, e)
  | "Iop_32to1", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 32 do throw (.typeMismatch 32 w)
    let (uBit, e) := e.freshU 4
    let (uRes, e) := e.freshU 1
    let e := e.addOps [
      .binary .INT_AND uBit v (.k 4 1),
      .binary .INT_NOTEQUAL uRes uBit (.k 4 0)
    ]
    return (1, uRes, e)
  | "Iop_Not1", [a] => do
    let (w, v, e) ← lowerExprL e a
    unless w == 1 do throw (.typeMismatch 1 w)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.unary .BOOL_NEGATE u v))
  | "Iop_Add8", [a, b] | "Iop_Add32", [a, b] | "Iop_Add64", [a, b] => do
    let w := if name == "Iop_Add8" then 8 else if name == "Iop_Add32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_ADD u va vb))
  | "Iop_Sub8", [a, b] | "Iop_Sub32", [a, b] | "Iop_Sub64", [a, b] => do
    let w := if name == "Iop_Sub8" then 8 else if name == "Iop_Sub32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_SUB u va vb))
  | "Iop_Mul8", [a, b] | "Iop_Mul32", [a, b] | "Iop_Mul64", [a, b] => do
    let w := if name == "Iop_Mul8" then 8 else if name == "Iop_Mul32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_MULT u va vb))
  | "Iop_And8", [a, b] | "Iop_And32", [a, b] | "Iop_And64", [a, b] => do
    let w := if name == "Iop_And8" then 8 else if name == "Iop_And32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_AND u va vb))
  | "Iop_Or8", [a, b] | "Iop_Or32", [a, b] | "Iop_Or64", [a, b] => do
    let w := if name == "Iop_Or8" then 8 else if name == "Iop_Or32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_OR u va vb))
  | "Iop_Xor8", [a, b] | "Iop_Xor32", [a, b] | "Iop_Xor64", [a, b] => do
    let w := if name == "Iop_Xor8" then 8 else if name == "Iop_Xor32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.emitXor bytes va vb
    return (w, u, e)
  | "Iop_Shr8", [a, b] | "Iop_Shr32", [a, b] | "Iop_Shr64", [a, b] => do
    let w := if name == "Iop_Shr8" then 8 else if name == "Iop_Shr32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == 8 do throw (.typeMismatch w wa)
    -- Fail closed unless shift count is statically proven `< w` (literal or bounded masked temp).
    let some ub := provedUpperBound e.tmps b | throw (.unboundedShift w)
    unless ub ≤ w do throw (.unboundedShift w)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_RIGHT u va vb))
  | "Iop_Shl8", [a, b] | "Iop_Shl32", [a, b] | "Iop_Shl64", [a, b] => do
    let w := if name == "Iop_Shl8" then 8 else if name == "Iop_Shl32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    unless wa == w do throw (.typeMismatch w wa)
    -- Varint.PCode has no INT_LEFT; accept constant shifts < w via INT_MULT (2^k), fail closed otherwise.
    let some amt := isConstVal b 8 | throw .dynamicShiftUnsupported
    unless amt < w do throw (.badConst 8 amt)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_MULT u va (.k bytes (2 ^ amt))))
  | "Iop_CmpEQ8", [a, b] | "Iop_CmpEQ32", [a, b] | "Iop_CmpEQ64", [a, b] => do
    let w := if name == "Iop_CmpEQ8" then 8 else if name == "Iop_CmpEQ32" then 32 else 64
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.binary .INT_EQUAL u va vb))
  | "Iop_CmpNE8", [a, b] | "Iop_CmpNE32", [a, b] | "Iop_CmpNE64", [a, b] => do
    let w := if name == "Iop_CmpNE8" then 8 else if name == "Iop_CmpNE32" then 32 else 64
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.binary .INT_NOTEQUAL u va vb))
  | "Iop_CmpLT32U", [a, b] | "Iop_CmpLT64U", [a, b] => do
    let w := if name == "Iop_CmpLT32U" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.emitLtU bytes va vb
    return (1, u, e)
  | "Iop_CmpLT32S", [a, b] | "Iop_CmpLT64S", [a, b] => do
    let w := if name == "Iop_CmpLT32S" then 32 else 64
    let (wa, va, e) ← lowerExprL e a
    let (wb, vb, e) ← lowerExprL e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.binary .INT_SLESS u va vb))
  | _, _ => .error (.unsupportedOp name args.length)

end

/-- Check contiguity of all `IMark`s in a statement list and return total byte length. -/
def checkMarks (startAddr : Nat) : List Raw.Stmt → Nat → Except BridgeError Nat
  | [], total =>
    if total == 0 then .error (.badMark startAddr 0 0) else .ok total
  | .mark addr len delta :: rest, total => do
    if delta != 0 || len == 0 || len > 15 then throw (.badMark addr len delta)
    if addr != startAddr + total then throw (.nonContiguousMarks (startAddr + total) addr)
    if addr + len ≥ bitMod 64 then throw (.pcOverflow (addr + len))
    checkMarks startAddr rest (total + len)
  | _ :: rest, total => checkMarks startAddr rest total

def lowerStmtsL (types : List Nat) (blockEnd nextTarget : Nat) :
    List Raw.Stmt → EmitL → Except BridgeError EmitL
  | [], e => do
    unless e.pending.isEmpty do throw .danglingLazyFlags
    unless nextTarget == blockEnd do throw (.nonContiguousBranch blockEnd nextTarget nextTarget)
    return e
  | .mark .. :: rest, e => lowerStmtsL types blockEnd nextTarget rest e
  | .wrTmp id expr :: rest, e => do
    let some declW := types[id]? | throw (.undeclaredTemp id)
    unless Vex.validWidth declW do throw (.badWidth declW)
    if (e.tmps.find? (·.1 == id)).isSome then throw (.redefinedTemp id)
    match expr with
    | .get off 64 =>
      if off == Vex.offCCOp then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        unless e.pending.isEmpty do throw .danglingLazyFlags
        lowerStmtsL types blockEnd nextTarget rest { e with tmps := (id, .ccOpReg) :: e.tmps }
      else if off == Vex.offCCDep1 then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        unless e.pending.isEmpty do throw .danglingLazyFlags
        lowerStmtsL types blockEnd nextTarget rest { e with tmps := (id, .ccDep1Reg) :: e.tmps }
      else if off == Vex.offCCDep2 then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        unless e.pending.isEmpty do throw .danglingLazyFlags
        lowerStmtsL types blockEnd nextTarget rest { e with tmps := (id, .ccDep2Reg) :: e.tmps }
      else if off == Vex.offCCNdep then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        lowerStmtsL types blockEnd nextTarget rest { e with tmps := (id, .ccNdepReg) :: e.tmps }
      else
        let bound := provedUpperBound e.tmps expr
        let (w, v, e) ← lowerExprL e expr
        unless w == declW do throw (.typeMismatch declW w)
        let bytes ← bitsToBytes w
        let (u, e) := e.freshU bytes
        let offU := match u with | .u o _ => o | _ => 0
        lowerStmtsL types blockEnd nextTarget rest
          { (e.addOp (.unary .COPY u v)) with tmps := (id, .val w offU bound) :: e.tmps }
    | _ =>
      let bound := provedUpperBound e.tmps expr
      let (w, v, e) ← lowerExprL e expr
      unless w == declW do throw (.typeMismatch declW w)
      let bytes ← bitsToBytes w
      let (u, e) := e.freshU bytes
      let offU := match u with | .u o _ => o | _ => 0
      lowerStmtsL types blockEnd nextTarget rest
        { (e.addOp (.unary .COPY u v)) with tmps := (id, .val w offU bound) :: e.tmps }
  | .put offset expr :: rest, e => do
    if offset == Vex.offRIP then
      let some _ := isConstVal expr 64 | throw .indirectNext
      lowerStmtsL types blockEnd nextTarget rest e
    else if offset == Vex.offRSP then
      throw .unsupportedStackWrite
    else if offset == Vex.offCCOp then
      unless e.pending.isEmpty do throw .danglingLazyFlags
      let some opCode := isConstVal expr 64 | throw (.unsupportedFlagOp 999)
      unless opCode == Vex.ccOpCopy || opCode == Vex.ccOpShrQ do
        throw (.unsupportedFlagOp opCode)
      lowerStmtsL types blockEnd nextTarget rest
        { e with tmps := invalidateCCMarkers e.tmps, pending := { op := some opCode } }
    else if offset == Vex.offCCDep1 then
      let some opCode := e.pending.op | throw .danglingLazyFlags
      unless e.pending.dep1.isNone do throw .danglingLazyFlags
      let (w, v, e) ← lowerExprL e expr
      unless w == 64 do throw (.typeMismatch 64 w)
      let (u1, e) := e.freshU 8
      let off1 := match u1 with | .u o _ => o | _ => 0
      let e := e.addOp (.unary .COPY u1 v)
      if opCode == Vex.ccOpCopy then
        let e ← e.commitFlags opCode u1 none
        lowerStmtsL types blockEnd nextTarget rest e
      else
        lowerStmtsL types blockEnd nextTarget rest
          { e with pending := { e.pending with dep1 := some off1 } }
    else if offset == Vex.offCCDep2 then
      let some opCode := e.pending.op | throw .danglingLazyFlags
      let some off1 := e.pending.dep1 | throw .danglingLazyFlags
      unless e.pending.dep2.isNone do throw .danglingLazyFlags
      let (w, v, e) ← lowerExprL e expr
      unless w == 64 do throw (.typeMismatch 64 w)
      let (u2, e) := e.freshU 8
      let e := e.addOp (.unary .COPY u2 v)
      let e ← e.commitFlags opCode (.u off1 8) (some u2)
      lowerStmtsL types blockEnd nextTarget rest e
    else if offset == Vex.offRDI then
      let (w, v, e) ← lowerExprL e expr
      unless w == 64 do throw (.typeMismatch 64 w)
      lowerStmtsL types blockEnd nextTarget rest (e.addOp (.unary .COPY .RDI v))
    else if offset == Vex.offRAX then
      let (w, v, e) ← lowerExprL e expr
      unless w == 64 do throw (.typeMismatch 64 w)
      lowerStmtsL types blockEnd nextTarget rest (e.addOp (.unary .COPY .RAX v))
    else
      throw (.unsupportedGuestOffset offset 64)
  | .store endian _ _ :: _, _ =>
    if endian != .le then .error .unsupportedEndian else .error .unsupportedMemoryOp
  | [.exit guardExpr taken jk ipOff], e => do
    unless jk == "Ijk_Boring" && ipOff == Vex.offRIP do throw (.badExit jk ipOff)
    unless taken < bitMod 64 do throw (.pcOverflow taken)
    unless e.pending.isEmpty do throw .danglingLazyFlags
    let (gw, gV, e) ← lowerExprL e guardExpr
    unless gw == 1 do throw (.typeMismatch 1 gw)
    if nextTarget == blockEnd then
      return e.addOp (.CBRANCH taken gV)
    else if taken == blockEnd then
      let (uNeg, e) := e.freshU 1
      return e.addOps [.unary .BOOL_NEGATE uNeg gV, .CBRANCH nextTarget uNeg]
    else
      throw (.nonContiguousBranch blockEnd taken nextTarget)
  | .exit .. :: _, _ => .error .nonFinalExit
  | .abiHint .. :: _, _ => .error .badRet
  | .opaque tag _ :: _, _ => .error (.opaqueNode tag)

def ghidraLengthRetOps : List Varint.Op := [
  .LOAD_RAM .RIP .RSP,
  .binary .INT_ADD .RSP .RSP (.k 8 8),
  .RETURN .RIP
]

/-- Collect all outgoing jump/fallthrough PCs of a VEX block (taken `.exit` targets plus
`Ijk_Boring` fallthrough `.const 64`). -/
def blockOutTargets (b : Raw.Block) : List Nat :=
  let exits := b.statements.filterMap fun st =>
    match st with | .exit _ taken _ _ => some taken | _ => none
  if b.jumpKind == "Ijk_Boring" then
    match isConstVal b.next 64 with
    | some nxt => nxt :: exits
    | none => exits
  else exits

end VexToGhidra

/-- **UNCHECKED / INTERNAL**: Translate a single flat Valgrind VEX `Raw.Block` into a
`LengthBlockPacket`, preserving all true variable-length x86 `MarkSpan`s.
Fails closed on non-flat IR, invalid (even unused) type declarations, statements before
the first `IMark`, unbounded shifts, or unsupported operations, but does NOT perform
whole-program duplicate-entry, entry-PC (`0`), or split-RET internal-PC disjointness checks
(a standalone block may target its own internal split-RET PC, and arbitrary starting PCs in
flattened output can land directly in a split RET). Callers must use the checked
whole-program entry point `vexToGhidraLengthPackets` at entry PC `0`. -/
def vexBlockToGhidraLengthPacket (b : Raw.Block) : Except BridgeError LengthBlockPacket := do
  unless b.ipOffset == Vex.offRIP do throw (.badExit b.jumpKind b.ipOffset)
  let (allMarks, totalLen) ← VexToGhidra.checkFlatVexBlock b
  if b.jumpKind == "Ijk_Ret" then
    let (body, some rs) := Vex.splitRetSuffix b.statements | throw .badRet
    let .tmp nextId := b.next | throw .badRet
    unless nextId == rs.tRet do throw .badRet
    for id in [rs.tRsp, rs.tRet, rs.tNewRsp, rs.tRed] do
      let some w := b.types[id]? | throw (.undeclaredTemp id)
      unless w == 64 do throw (.typeMismatch 64 w)
    if body.isEmpty then
      return {
        entry := b.address
        bodyMarks := [⟨b.address, rs.retLen⟩]
        retMark? := none
        instrs := [⟨b.address, rs.retLen, VexToGhidra.ghidraLengthRetOps⟩]
      }
    else
      let (bodyMarks, bodyLen) ← VexToGhidra.checkMarksStrict b.address body
      unless b.address + bodyLen == rs.retPc do
        throw (.nonContiguousMarks (b.address + bodyLen) rs.retPc)
      let e ← VexToGhidra.lowerStmtsL b.types rs.retPc rs.retPc body {}
      for id in [rs.tRsp, rs.tRet, rs.tNewRsp, rs.tRed] do
        if (e.tmps.find? (·.1 == id)).isSome then throw (.redefinedTemp id)
      return {
        entry := b.address
        bodyMarks := bodyMarks
        retMark? := some ⟨rs.retPc, rs.retLen⟩
        instrs := [
          ⟨b.address, bodyLen, e.ops⟩,
          ⟨rs.retPc, rs.retLen, VexToGhidra.ghidraLengthRetOps⟩
        ]
      }
  else if b.jumpKind == "Ijk_Boring" then
    let some nextTarget := VexToGhidra.isConstVal b.next 64 | throw .indirectNext
    let blockEnd := b.address + totalLen
    let e ← VexToGhidra.lowerStmtsL b.types blockEnd nextTarget b.statements {}
    return {
      entry := b.address
      bodyMarks := allMarks
      retMark? := none
      instrs := [⟨b.address, totalLen, e.ops⟩]
    }
  else
    throw (.badExit b.jumpKind b.ipOffset)

/-- Fail closed if any outgoing target of any VEX block hits `forbidden`. -/
def checkBlocksTargetsDisjoint (forbidden : List Nat) : List Raw.Block → Except BridgeError Unit
  | [] => .ok ()
  | b :: rest => do
    checkTargetsDisjoint forbidden (VexToGhidra.blockOutTargets b)
    checkBlocksTargetsDisjoint forbidden rest

/-- Translate a complete Valgrind VEX program into explicit block-level `LengthBlockPacket`s.
Rejects empty programs, duplicate block entries, duplicate emitted PCs, and any program
where the entry PC `0` or any source jump/fallthrough targets an internal split-RET PC. -/
def vexToGhidraLengthPackets (blocks : List Raw.Block) :
    Except BridgeError (List LengthBlockPacket) := do
  if blocks.isEmpty then throw .emptyProgram
  checkDistinctNat (blocks.map (·.address))
  let packets ← blocks.mapM vexBlockToGhidraLengthPacket
  let flat := lengthPacketsToInstrs packets
  checkDistinctNat (flat.map (·.pc))
  let internalRetPcs := packets.filterMap fun p => p.retMark?.map (·.pc)
  if internalRetPcs.contains 0 then throw (.targetHitsInternalRet 0)
  checkBlocksTargetsDisjoint internalRetPcs blocks
  return packets

/-- Executable `Varint.Instr` projection of `vexToGhidraLengthPackets` (note: this is a
block-level executable P-code group, NOT a single-instruction x86 image; see
`vexToGhidraLengthPackets` for the preserved `MarkSpan` boundaries). -/
def vexToGhidraLength (blocks : List Raw.Block) : Except BridgeError (List Varint.Instr) :=
  (vexToGhidraLengthPackets blocks).map lengthPacketsToInstrs

end Silmaril.Machine.Ghidra.Varint.VexGhidra
