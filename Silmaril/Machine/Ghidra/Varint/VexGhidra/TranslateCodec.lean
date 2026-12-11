module

public import Silmaril.Machine.Ghidra.Varint.Codec.Run
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength

/-! # Bidirectional translator between Valgrind VEX IRSB and Ghidra raw p-code (`Codec` profile)

Concrete AST-to-AST translation in both directions for memory-backed SQLite varint
codec code (short `put` and short `get`, and arbitrary admitted `Codec.PCode` /
memory-backed LibVEX IRSB programs):
- `ghidraCodecInstrToVex` / `ghidraCodecToVex`:
    `List Codec.Instr → Except BridgeError (List Vex.Raw.Block)`
- `vexBlockToGhidraCodec` / `vexToGhidraCodec`:
    `List Vex.Raw.Block → Except BridgeError (List Codec.Instr)`

Preserves Harvard code/data separation, little-endian caller RAM accesses
(`LDle:I8`, `STle` 1B/8B), ordered memory events, first-fault semantics,
AMD64 register aliasing (`RAX/EAX/AL`, `RCX/ECX/CL`, `RDX/EDX/DL`, `RSI/ESI/SIL`,
`R8/R8D/R8B`, `R9/R9D`, `RDI`, `RSP` reads), VEX lazy flags (`COPY`, `SUBQ`,
`LOGICB`, `LOGICL`, `SHRQ`), and checked `RET` linkage. Fails closed outside the
stated domain.
-/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra

open Vex

/-! ## Direction 1: Ghidra `Codec.PCode` → Valgrind VEX `Raw.Block` -/

namespace GhidraToVex

def readCodecVarnode (e : Emit) : Codec.Varnode → Except BridgeError (Nat × Nat × Bool × Emit)
  | .RAX => let (t, e) := e.freshTmp 64 (.get Vex.offRAX 64); .ok (64, t, false, e)
  | .EAX =>
    let (t64, e) := e.freshTmp 64 (.get Vex.offRAX 64)
    let (t32, e) := e.freshTmp 32 (.op "Iop_64to32" [.tmp t64])
    .ok (32, t32, false, e)
  | .AL => let (t, e) := e.freshTmp 8 (.get Vex.offRAX 8); .ok (8, t, false, e)
  | .RCX => let (t, e) := e.freshTmp 64 (.get Vex.offRCX 64); .ok (64, t, false, e)
  | .ECX =>
    let (t64, e) := e.freshTmp 64 (.get Vex.offRCX 64)
    let (t32, e) := e.freshTmp 32 (.op "Iop_64to32" [.tmp t64])
    .ok (32, t32, false, e)
  | .CL => let (t, e) := e.freshTmp 8 (.get Vex.offRCX 8); .ok (8, t, false, e)
  | .RDX => let (t, e) := e.freshTmp 64 (.get Vex.offRDX 64); .ok (64, t, false, e)
  | .EDX =>
    let (t64, e) := e.freshTmp 64 (.get Vex.offRDX 64)
    let (t32, e) := e.freshTmp 32 (.op "Iop_64to32" [.tmp t64])
    .ok (32, t32, false, e)
  | .DL => let (t, e) := e.freshTmp 8 (.get Vex.offRDX 8); .ok (8, t, false, e)
  | .RDI => let (t, e) := e.freshTmp 64 (.get Vex.offRDI 64); .ok (64, t, false, e)
  | .RSI => let (t, e) := e.freshTmp 64 (.get Vex.offRSI 64); .ok (64, t, false, e)
  | .ESI =>
    let (t64, e) := e.freshTmp 64 (.get Vex.offRSI 64)
    let (t32, e) := e.freshTmp 32 (.op "Iop_64to32" [.tmp t64])
    .ok (32, t32, false, e)
  | .SIL => let (t, e) := e.freshTmp 8 (.get Vex.offRSI 8); .ok (8, t, false, e)
  | .R8 => let (t, e) := e.freshTmp 64 (.get Vex.offR8 64); .ok (64, t, false, e)
  | .R8D =>
    let (t64, e) := e.freshTmp 64 (.get Vex.offR8 64)
    let (t32, e) := e.freshTmp 32 (.op "Iop_64to32" [.tmp t64])
    .ok (32, t32, false, e)
  | .R8B => let (t, e) := e.freshTmp 8 (.get Vex.offR8 8); .ok (8, t, false, e)
  | .R9 => let (t, e) := e.freshTmp 64 (.get Vex.offR9 64); .ok (64, t, false, e)
  | .R9D =>
    let (t64, e) := e.freshTmp 64 (.get Vex.offR9 64)
    let (t32, e) := e.freshTmp 32 (.op "Iop_64to32" [.tmp t64])
    .ok (32, t32, false, e)
  | .RSP => let (t, e) := e.freshTmp 64 (.get Vex.offRSP 64); .ok (64, t, false, e)
  | .RIP => .error .unsupportedRipAccess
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

def writeCodecVarnode (e : Emit) (dst : Codec.Varnode) (bits valTmp : Nat) (isBool : Bool) :
    Except BridgeError Emit :=
  match dst with
  | .RAX => if bits == 64 then .ok (e.putStmt Vex.offRAX (.tmp valTmp)) else .error (.typeMismatch 64 bits)
  | .EAX => if bits == 32 then .ok (e.putLow32 Vex.offRAX valTmp) else .error (.typeMismatch 32 bits)
  | .RCX => if bits == 64 then .ok (e.putStmt Vex.offRCX (.tmp valTmp)) else .error (.typeMismatch 64 bits)
  | .ECX => if bits == 32 then .ok (e.putLow32 Vex.offRCX valTmp) else .error (.typeMismatch 32 bits)
  | .RDX => if bits == 64 then .ok (e.putStmt Vex.offRDX (.tmp valTmp)) else .error (.typeMismatch 64 bits)
  | .EDX => if bits == 32 then .ok (e.putLow32 Vex.offRDX valTmp) else .error (.typeMismatch 32 bits)
  | .RDI => if bits == 64 then .ok (e.putStmt Vex.offRDI (.tmp valTmp)) else .error (.typeMismatch 64 bits)
  | .RSI => if bits == 64 then .ok (e.putStmt Vex.offRSI (.tmp valTmp)) else .error (.typeMismatch 64 bits)
  | .ESI => if bits == 32 then .ok (e.putLow32 Vex.offRSI valTmp) else .error (.typeMismatch 32 bits)
  | .R8  => if bits == 64 then .ok (e.putStmt Vex.offR8 (.tmp valTmp)) else .error (.typeMismatch 64 bits)
  | .R8D => if bits == 32 then .ok (e.putLow32 Vex.offR8 valTmp) else .error (.typeMismatch 32 bits)
  | .R9  => if bits == 64 then .ok (e.putStmt Vex.offR9 (.tmp valTmp)) else .error (.typeMismatch 64 bits)
  | .R9D => if bits == 32 then .ok (e.putLow32 Vex.offR9 valTmp) else .error (.typeMismatch 32 bits)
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
    unless off % 8 == 0 && (n == 1 || n == 4 || n == 8) do throw (.unalignedTemp off n)
    let expectedBits ← bytesToBits n
    unless bits == expectedBits do throw (.typeMismatch expectedBits bits)
    return { e with tempMap := (off, n, valTmp, isBool) :: e.tempMap }
  | .k .. => .error .badOperand
  | .AL | .CL | .DL | .SIL | .R8B => .error (.unsupportedGuestOffset 0 8)
  | .RSP => .error .unsupportedStackWrite
  | .RIP => .error .unsupportedRipAccess

def emitCodecUnary (e : Emit) (op : Codec.Unary) (dst a : Codec.Varnode) :
    Except BridgeError Emit := do
  unless op.widths dst.size a.size do throw (.typeMismatch (8 * dst.size) (8 * a.size))
  let dstBits ← bytesToBits dst.size
  let (aBits, aTmp, aBool, e) ← readCodecVarnode e a
  let (resTmp, resBool, e) ← match op with
    | .COPY => pure (aTmp, aBool, e)
    | .INT_ZEXT =>
      match aBits, dstBits with
      | 8, 32 => let (t, e) := e.freshTmp 32 (.op "Iop_8Uto32" [.tmp aTmp]); pure (t, false, e)
      | 8, 64 => let (t, e) := e.freshTmp 64 (.op "Iop_8Uto64" [.tmp aTmp]); pure (t, false, e)
      | 32, 64 => let (t, e) := e.freshTmp 64 (.op "Iop_32Uto64" [.tmp aTmp]); pure (t, false, e)
      | _, _ => throw (.typeMismatch dstBits aBits)
    | .INT_SEXT =>
      match aBits, dstBits with
      | 8, 32 => let (t, e) := e.freshTmp 32 (.op "Iop_8Sto32" [.tmp aTmp]); pure (t, false, e)
      | 8, 64 => let (t, e) := e.freshTmp 64 (.op "Iop_8Sto64" [.tmp aTmp]); pure (t, false, e)
      | 32, 64 => let (t, e) := e.freshTmp 64 (.op "Iop_32Sto64" [.tmp aTmp]); pure (t, false, e)
      | _, _ => throw (.typeMismatch dstBits aBits)
    | .BOOL_NEGATE =>
      let (eq0, e) := e.freshTmp 1 (.op "Iop_CmpEQ8" [.tmp aTmp, .const 8 0])
      let (t, e) := e.freshTmp 8 (.op "Iop_1Uto8" [.tmp eq0])
      pure (t, true, e)
    | .POPCOUNT =>
      let (t, e) ← e.swarPopcount aBits aTmp
      pure (t, false, e)
  writeCodecVarnode e dst dstBits resTmp resBool

def emitCodecBinary (e : Emit) (op : Codec.Binary) (dst a b : Codec.Varnode) :
    Except BridgeError Emit := do
  unless op.widths dst.size a.size b.size do throw (.typeMismatch (8 * dst.size) (8 * a.size))
  let dstBits ← bytesToBits dst.size
  let (aBits, aTmp, aBool, e) ← readCodecVarnode e a
  let (bBits, bTmp, bBool, e) ← readCodecVarnode e b
  let (resTmp, resBool, e) ← match op with
    | .INT_ADD => let n ← opForWidth "Iop_Add" aBits; let (t, e) := e.freshTmp aBits (.op n [.tmp aTmp, .tmp bTmp]); pure (t, false, e)
    | .INT_SUB => let n ← opForWidth "Iop_Sub" aBits; let (t, e) := e.freshTmp aBits (.op n [.tmp aTmp, .tmp bTmp]); pure (t, false, e)
    | .INT_MULT => let n ← opForWidth "Iop_Mul" aBits; let (t, e) := e.freshTmp aBits (.op n [.tmp aTmp, .tmp bTmp]); pure (t, false, e)
    | .INT_AND =>
      let n ← opForWidth "Iop_And" aBits
      let (t, e) := e.freshTmp aBits (.op n [.tmp aTmp, .tmp bTmp])
      pure (t, aBits == 8 && (aBool || bBool), e)
    | .INT_OR =>
      let n ← opForWidth "Iop_Or" aBits
      let (t, e) := e.freshTmp aBits (.op n [.tmp aTmp, .tmp bTmp])
      pure (t, aBits == 8 && aBool && bBool, e)
    | .INT_XOR =>
      let n ← opForWidth "Iop_Xor" aBits
      let (t, e) := e.freshTmp aBits (.op n [.tmp aTmp, .tmp bTmp])
      pure (t, aBits == 8 && aBool && bBool, e)
    | .INT_RIGHT => let (t, e) ← e.emitShift "Iop_Shr" aBits aTmp bBits bTmp; pure (t, false, e)
    | .INT_LEFT => let (t, e) ← e.emitShift "Iop_Shl" aBits aTmp bBits bTmp; pure (t, false, e)
    | .INT_EQUAL => let (t, e) ← e.emitCmp "EQ" aBits aTmp bTmp; pure (t, true, e)
    | .INT_NOTEQUAL => let (t, e) ← e.emitCmp "NE" aBits aTmp bTmp; pure (t, true, e)
    | .INT_LESS => let (t, e) ← e.emitCmp "LTU" aBits aTmp bTmp; pure (t, true, e)
    | .INT_SLESS => let (t, e) ← e.emitCmp "LTS" aBits aTmp bTmp; pure (t, true, e)
    | .INT_CARRY => let (t, e) ← e.emitCarry aBits aTmp bTmp; pure (t, true, e)
    | .INT_SCARRY => let (t, e) ← e.emitSCarry aBits aTmp bTmp; pure (t, true, e)
    | .INT_SBORROW => let (t, e) ← e.emitSBorrow aBits aTmp bTmp; pure (t, true, e)
    | .BOOL_OR =>
      let (orV, e) := e.freshTmp 8 (.op "Iop_Or8" [.tmp aTmp, .tmp bTmp])
      let (nz, e) := e.freshTmp 1 (.op "Iop_CmpNE8" [.tmp orV, .const 8 0])
      let (t, e) := e.freshTmp 8 (.op "Iop_1Uto8" [.tmp nz])
      pure (t, true, e)
  writeCodecVarnode e dst dstBits resTmp resBool

/-- Emit ops for a `Codec.Instr`, returning `(emitState, nextTarget)`. -/
def emitCodecOps (fallthrough : Nat) :
    List Codec.Op → Emit → Except BridgeError (Emit × Nat)
  | [], e => .ok (e.flushFlags, fallthrough)
  | .unary op dst a :: rest, e => do
    let e ← emitCodecUnary e op dst a
    emitCodecOps fallthrough rest e
  | .binary op dst a b :: rest, e => do
    let e ← emitCodecBinary e op dst a b
    emitCodecOps fallthrough rest e
  | .LOAD_RAM dst addr :: rest, e => do
    unless dst.size == 1 && addr.size == 8 do throw (.typeMismatch 8 (8 * dst.size))
    let (aBits, aTmp, _, e) ← readCodecVarnode e addr
    unless aBits == 64 do throw (.typeMismatch 64 aBits)
    let (valTmp, e) := e.freshTmp 8 (.load .le 8 (.tmp aTmp))
    let e ← writeCodecVarnode e dst 8 valTmp false
    emitCodecOps fallthrough rest e
  | .STORE_RAM addr src :: rest, e => do
    unless addr.size == 8 do throw (.typeMismatch 64 (8 * addr.size))
    unless src.size == 1 || src.size == 8 do throw (.badWidth (8 * src.size))
    let (aBits, aTmp, _, e) ← readCodecVarnode e addr
    unless aBits == 64 do throw (.typeMismatch 64 aBits)
    let (_, sTmp, _, e) ← readCodecVarnode e src
    let e := e.addStmt (.store .le (.tmp aTmp) (.tmp sTmp))
    emitCodecOps fallthrough rest e
  | [.CBRANCH target cond], e => do
    unless cond.size == 1 do throw (.typeMismatch 8 (8 * cond.size))
    unless target < bitMod 64 do throw (.pcOverflow target)
    let (_, cTmp, _, e) ← readCodecVarnode e cond
    let e := e.flushFlags
    let (g1, e) := e.freshTmp 1 (.op "Iop_CmpNE8" [.tmp cTmp, .const 8 0])
    return (e.addStmt (.exit (.tmp g1) target "Ijk_Boring" Vex.offRIP), fallthrough)
  | [.BRANCH target], e => do
    unless target < bitMod 64 do throw (.pcOverflow target)
    return (e.flushFlags, target)
  | .CBRANCH .. :: _, _ | .BRANCH .. :: _, _ => .error .nonFinalExit
  | .RETURN .. :: _, _ => .error .badRet

end GhidraToVex

/-- Executable block-level P-code packet produced by `vexToGhidraCodecPackets`.
Explicitly distinct from a single-instruction x86 image (`List Codec.Instr`):
preserves the exact original variable-length `MarkSpan` boundaries of the source
VEX IRSB (body marks plus optional terminal `RET` mark) so reverse translation
re-emits true instruction marks without inventing synthetic 15-byte chunks. -/
structure CodecBlockPacket where
  entry : Nat
  bodyMarks : List MarkSpan
  retMark? : Option MarkSpan := none
  instrs : List Codec.Instr
  deriving DecidableEq, Repr

/-- Flatten a block-level codec packet program to its executable `Codec.Instr` list. -/
def codecPacketsToInstrs (ps : List CodecBlockPacket) : List Codec.Instr :=
  (ps.map (·.instrs)).flatten

/-- **UNCHECKED / INTERNAL**: Translate a single raw x86-instruction `Codec.Instr`
(`1 ≤ size ≤ 15`) into a flat Valgrind VEX `Raw.Block` with its exact single
`IMark(i.pc, i.size, 0)`. Does NOT perform whole-program duplicate-entry or
overlapping-span validation; callers must use `ghidraCodecToVex` for validated
whole-program conversion. Rejects `size = 0` and `size > 15`. -/
def ghidraCodecInstrToVex (i : Codec.Instr) : Except BridgeError Raw.Block := do
  if i.size == 0 || i.size > 15 then throw (.badMark i.pc i.size 0)
  let fallthrough := i.pc + i.size
  if fallthrough ≥ bitMod 64 then throw (.pcOverflow fallthrough)
  match i.ops with
  | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
    return GhidraToVex.emitRetBlock i.pc i.size
  | _ =>
    let e0 : GhidraToVex.Emit := { stmts := [.mark i.pc i.size 0] }
    let (e, nextPC) ← GhidraToVex.emitCodecOps fallthrough i.ops e0
    return {
      address := i.pc
      types := e.types
      statements := e.stmts
      next := .const 64 nextPC
      jumpKind := "Ijk_Boring"
      ipOffset := Vex.offRIP
    }

/-- **UNCHECKED / INTERNAL**: Translate a single `CodecBlockPacket` back into a flat
Valgrind VEX `Raw.Block`, preserving its exact original variable-length `MarkSpan`s.
Does NOT perform whole-program duplicate-entry, named-entry (`put`/`helper`/`get`),
overlapping-span, or split-RET internal-PC disjointness validation (a standalone packet can
target its own `retMark?`); callers must use `ghidraCodecPacketsToVex` for validated
whole-program conversion. Note: whole-program packet emission places `IMark`s at
packet/body boundaries and conservatively rejects dead `BRANCH`/`RETURN` fallthroughs
that collide with an internal `retMark?`. -/
def ghidraCodecPacketToVex (p : CodecBlockPacket) : Except BridgeError Raw.Block := do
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
      let (e, nextPC) ← GhidraToVex.emitCodecOps bodyEnd i.ops e0
      return {
        address := p.entry
        types := e.types
        statements := e.stmts
        next := .const 64 nextPC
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
    let (e, nextPC) ← GhidraToVex.emitCodecOps rm.pc iBody.ops e0
    unless nextPC == rm.pc do throw .badPacketMarks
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

/-- Translate a complete raw single-instruction Ghidra `Codec.Instr` program into a list
of flat VEX `Raw.Block`s. Fails closed on duplicate PCs, sizes outside `1..15`, or
overlapping instruction spans. -/
def ghidraCodecToVex (prog : List Codec.Instr) : Except BridgeError (List Raw.Block) := do
  if prog.isEmpty then throw .emptyProgram
  checkDistinctNat (prog.map (·.pc))
  checkNonOverlappingSpans (prog.map fun i => (i.pc, i.size))
  prog.mapM ghidraCodecInstrToVex

/-- Collect all explicit `.CBRANCH` / `.BRANCH` targets in a `Codec.Op` list. -/
def codecOpTargets (ops : List Codec.Op) : List Nat :=
  ops.filterMap fun op =>
    match op with
    | .CBRANCH target _ | .BRANCH target => some target
    | _ => none

/-- Fail closed if any codec packet's explicit branch targets or non-RET fallthroughs hit `forbidden`. -/
def checkCodecPacketTargetsDisjoint (forbidden : List Nat) : List CodecBlockPacket → Except BridgeError Unit
  | [] => .ok ()
  | p :: rest => do
    checkTargetsDisjoint forbidden ((p.instrs.map fun i => codecOpTargets i.ops).flatten)
    if p.retMark?.isNone then
      checkTargetsDisjoint forbidden (p.instrs.map fun i => i.pc + i.size)
    checkCodecPacketTargetsDisjoint forbidden rest

/-- Translate a block-level `CodecBlockPacket` program into flat VEX `Raw.Block`s,
preserving each packet's exact variable-length x86 instruction marks.
Rejects empty programs, duplicate entries/PCs, and any explicit branch/fallthrough or
codec entry (`put`/`helper`/`get`) targeting an internal split-RET PC. -/
def ghidraCodecPacketsToVex (ps : List CodecBlockPacket) : Except BridgeError (List Raw.Block) := do
  if ps.isEmpty then throw .emptyProgram
  checkDistinctNat (ps.map (·.entry))
  let flat := codecPacketsToInstrs ps
  checkDistinctNat (flat.map (·.pc))
  let internalRetPcs := ps.filterMap fun p => p.retMark?.map (·.pc)
  checkTargetsDisjoint internalRetPcs [Codec.Entry.put.pc, Codec.Entry.helper.pc, Codec.Entry.get.pc]
  checkCodecPacketTargetsDisjoint internalRetPcs ps
  ps.mapM ghidraCodecPacketToVex

/-! ## Direction 2: Valgrind VEX `Raw.Block` → Ghidra `Codec.PCode` -/

namespace VexToGhidra

structure EmitC where
  nextU : Nat := 0x1000
  ops : List Codec.Op := []
  tmps : List (Nat × TmpBinding) := []
  pending : PendingCC := {}
  deriving Repr

def EmitC.freshU (e : EmitC) (bytes : Nat) : Codec.Varnode × EmitC :=
  let off := e.nextU
  (.u off bytes, { e with nextU := off + 8 })

def EmitC.addOp (e : EmitC) (op : Codec.Op) : EmitC :=
  { e with ops := e.ops ++ [op] }

def EmitC.addOps (e : EmitC) (xs : List Codec.Op) : EmitC :=
  { e with ops := e.ops ++ xs }

/-- Exact 64→32 truncation via save/restore of `RAX`/`EAX` aliasing. -/
def EmitC.emitTrunc64to32 (e : EmitC) (src64 : Codec.Varnode) : Codec.Varnode × EmitC :=
  let (uSave, e) := e.freshU 8
  let (uLo, e) := e.freshU 4
  let e := e.addOps [
    .unary .COPY uSave .RAX,
    .unary .COPY .RAX src64,
    .unary .COPY uLo .EAX,
    .unary .COPY .RAX uSave
  ]
  (uLo, e)

/-- Exact 64→8 truncation via save/restore of `RAX`/`AL` aliasing. -/
def EmitC.emitTrunc64to8 (e : EmitC) (src64 : Codec.Varnode) : Codec.Varnode × EmitC :=
  let (uSave, e) := e.freshU 8
  let (uLo, e) := e.freshU 1
  let e := e.addOps [
    .unary .COPY uSave .RAX,
    .unary .COPY .RAX src64,
    .unary .COPY uLo .AL,
    .unary .COPY .RAX uSave
  ]
  (uLo, e)

/-- Branchless `ITE(cond1, tVal, fVal)` in `Codec.PCode`. -/
def EmitC.emitIte (e : EmitC) (bytes : Nat) (cond1 tVal fVal : Codec.Varnode) :
    Codec.Varnode × EmitC :=
  let (cW, e) :=
    if bytes == 1 then (cond1, e)
    else
      let (u, e) := e.freshU bytes
      (u, e.addOp (.unary .INT_ZEXT u cond1))
  let maxVal := Codec.modulus bytes - 1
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

def EmitC.emitParity8 (e : EmitC) (src8 : Codec.Varnode) (dst1 : Codec.Varnode) : EmitC :=
  let (uLow, e) := e.freshU 8
  let (uPop, e) := e.freshU 1
  let (uBit, e) := e.freshU 1
  e.addOps [
    .binary .INT_AND uLow src8 (.k 8 255),
    .unary .POPCOUNT uPop uLow,
    .binary .INT_AND uBit uPop (.k 1 1),
    .binary .INT_EQUAL dst1 uBit (.k 1 0)
  ]

def EmitC.emitBitTest (e : EmitC) (src64 : Codec.Varnode) (bit : Nat) (dst1 : Codec.Varnode) : EmitC :=
  let (uMask, e) := e.freshU 8
  e.addOps [
    .binary .INT_AND uMask src64 (.k 8 (2 ^ bit)),
    .binary .INT_NOTEQUAL dst1 uMask (.k 8 0)
  ]

/-- Commit all 5 supported LibVEX lazy-flag recipes (`COPY`, `SUBQ`, `LOGICB`, `LOGICL`, `SHRQ`)
into Ghidra's eager `.CF/.PF/.ZF/.SF/.OF` registers. -/
def EmitC.commitFlags (e : EmitC) (opCode : Nat) (uDep1 : Codec.Varnode)
    (uDep2? : Option Codec.Varnode) : Except BridgeError EmitC := do
  if opCode == Vex.ccOpCopy then
    let e := e.emitBitTest uDep1 0 .CF
    let e := e.emitBitTest uDep1 2 .PF
    let e := e.emitBitTest uDep1 6 .ZF
    let e := e.emitBitTest uDep1 7 .SF
    let e := e.emitBitTest uDep1 11 .OF
    return { e with pending := {} }
  else if opCode == Vex.ccOpSubQ then
    let some uDep2 := uDep2? | throw .danglingLazyFlags
    let (uRes, e) := e.freshU 8
    let e := e.addOps [
      .binary .INT_LESS .CF uDep1 uDep2,
      .binary .INT_SBORROW .OF uDep1 uDep2,
      .binary .INT_SUB uRes uDep1 uDep2,
      .binary .INT_SLESS .SF uRes (.k 8 0),
      .binary .INT_EQUAL .ZF uRes (.k 8 0)
    ]
    let e := e.emitParity8 uRes .PF
    return { e with pending := {} }
  else if opCode == Vex.ccOpLogicB then
    let some _ := uDep2? | throw .danglingLazyFlags
    let (u1, e) := e.emitTrunc64to8 uDep1
    let e := e.addOps [
      .unary .COPY .CF (.k 1 0),
      .unary .COPY .OF (.k 1 0),
      .binary .INT_SLESS .SF u1 (.k 1 0),
      .binary .INT_EQUAL .ZF u1 (.k 1 0)
    ]
    let e := e.emitParity8 uDep1 .PF
    return { e with pending := {} }
  else if opCode == Vex.ccOpLogicL then
    let some _ := uDep2? | throw .danglingLazyFlags
    let (u4, e) := e.emitTrunc64to32 uDep1
    let e := e.addOps [
      .unary .COPY .CF (.k 1 0),
      .unary .COPY .OF (.k 1 0),
      .binary .INT_SLESS .SF u4 (.k 4 0),
      .binary .INT_EQUAL .ZF u4 (.k 4 0)
    ]
    let e := e.emitParity8 uDep1 .PF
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

def EmitC.emitArchCond (e : EmitC) (cond : Nat) : Except BridgeError (Codec.Varnode × EmitC) := do
  let emit1 (flag : Codec.Varnode) (neg : Bool) : Codec.Varnode × EmitC :=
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
    let e := e.addOps [.binary .BOOL_OR uOr .CF .ZF, .unary .INT_ZEXT u8 uOr]
    .ok (u8, e)
  else if cond == Vex.condNBE then
    let (uOr, e) := e.freshU 1
    let (uNeg, e) := e.freshU 1
    let (u8, e) := e.freshU 8
    let e := e.addOps [
      .binary .BOOL_OR uOr .CF .ZF,
      .unary .BOOL_NEGATE uNeg uOr,
      .unary .INT_ZEXT u8 uNeg
    ]
    .ok (u8, e)
  else
    .error (.unsupportedCondCode cond)

def EmitC.emitLazyCond (e : EmitC) (cond opCode : Nat) (uDep1 uDep2 : Codec.Varnode) :
    Except BridgeError (Codec.Varnode × EmitC) := do
  let (fCF, fPF, fZF, fSF, fOF, e) ←
    if opCode == Vex.ccOpCopy then
      let (cf, e) := e.freshU 1; let e := e.emitBitTest uDep1 0 cf
      let (pf, e) := e.freshU 1; let e := e.emitBitTest uDep1 2 pf
      let (zf, e) := e.freshU 1; let e := e.emitBitTest uDep1 6 zf
      let (sf, e) := e.freshU 1; let e := e.emitBitTest uDep1 7 sf
      let (of_, e) := e.freshU 1; let e := e.emitBitTest uDep1 11 of_
      pure (cf, pf, zf, sf, of_, e)
    else if opCode == Vex.ccOpSubQ then
      let (cf, e) := e.freshU 1
      let (of_, e) := e.freshU 1
      let (uRes, e) := e.freshU 8
      let (sf, e) := e.freshU 1
      let (zf, e) := e.freshU 1
      let (pf, e) := e.freshU 1
      let e := e.addOps [
        .binary .INT_LESS cf uDep1 uDep2,
        .binary .INT_SBORROW of_ uDep1 uDep2,
        .binary .INT_SUB uRes uDep1 uDep2,
        .binary .INT_SLESS sf uRes (.k 8 0),
        .binary .INT_EQUAL zf uRes (.k 8 0)
      ]
      let e := e.emitParity8 uRes pf
      pure (cf, pf, zf, sf, of_, e)
    else if opCode == Vex.ccOpLogicB then
      let (u1, e) := e.emitTrunc64to8 uDep1
      let (cf, e) := e.freshU 1
      let (of_, e) := e.freshU 1
      let (sf, e) := e.freshU 1
      let (zf, e) := e.freshU 1
      let (pf, e) := e.freshU 1
      let e := e.addOps [
        .unary .COPY cf (.k 1 0),
        .unary .COPY of_ (.k 1 0),
        .binary .INT_SLESS sf u1 (.k 1 0),
        .binary .INT_EQUAL zf u1 (.k 1 0)
      ]
      let e := e.emitParity8 uDep1 pf
      pure (cf, pf, zf, sf, of_, e)
    else if opCode == Vex.ccOpLogicL then
      let (u4, e) := e.emitTrunc64to32 uDep1
      let (cf, e) := e.freshU 1
      let (of_, e) := e.freshU 1
      let (sf, e) := e.freshU 1
      let (zf, e) := e.freshU 1
      let (pf, e) := e.freshU 1
      let e := e.addOps [
        .unary .COPY cf (.k 1 0),
        .unary .COPY of_ (.k 1 0),
        .binary .INT_SLESS sf u4 (.k 4 0),
        .binary .INT_EQUAL zf u4 (.k 4 0)
      ]
      let e := e.emitParity8 uDep1 pf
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
  let pick (f : Codec.Varnode) (neg : Bool) : Codec.Varnode × EmitC :=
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
    let e := e.addOps [.binary .BOOL_OR uOr fCF fZF, .unary .INT_ZEXT u8 uOr]
    .ok (u8, e)
  else if cond == Vex.condNBE then
    let (uOr, e) := e.freshU 1
    let (uNeg, e) := e.freshU 1
    let (u8, e) := e.freshU 8
    let e := e.addOps [.binary .BOOL_OR uOr fCF fZF, .unary .BOOL_NEGATE uNeg uOr, .unary .INT_ZEXT u8 uNeg]
    .ok (u8, e)
  else
    .error (.unsupportedCondCode cond)

def isCCRegMarkerC (e : EmitC) (expectedOff : Nat) (expectedMarker : TmpBinding) : Raw.Expr → Bool
  | .get off 64 => off == expectedOff
  | .tmp id =>
    match e.tmps.find? (·.1 == id) with
    | some (_, b) => b == expectedMarker
    | none => false
  | _ => false

def codecRegOfGet (offset width : Nat) : Except BridgeError Codec.Varnode :=
  if offset == Vex.offRIP then .error .unsupportedRipAccess
  else if width == 64 then
    if offset == Vex.offRAX then .ok .RAX
    else if offset == Vex.offRCX then .ok .RCX
    else if offset == Vex.offRDX then .ok .RDX
    else if offset == Vex.offRSP then .ok .RSP
    else if offset == Vex.offRSI then .ok .RSI
    else if offset == Vex.offRDI then .ok .RDI
    else if offset == Vex.offR8  then .ok .R8
    else if offset == Vex.offR9  then .ok .R9
    else .error (.unsupportedGuestOffset offset width)
  else if width == 32 then
    if offset == Vex.offRAX then .ok .EAX
    else if offset == Vex.offRCX then .ok .ECX
    else if offset == Vex.offRDX then .ok .EDX
    else if offset == Vex.offRSI then .ok .ESI
    else if offset == Vex.offR8  then .ok .R8D
    else if offset == Vex.offR9  then .ok .R9D
    else .error (.unsupportedGuestOffset offset width)
  else if width == 8 then
    if offset == Vex.offRAX then .ok .AL
    else if offset == Vex.offRCX then .ok .CL
    else if offset == Vex.offRDX then .ok .DL
    else if offset == Vex.offRSI then .ok .SIL
    else if offset == Vex.offR8  then .ok .R8B
    else .error (.unsupportedGuestOffset offset width)
  else
    .error (.unsupportedGuestOffset offset width)

def codecRegOfPut64 (offset : Nat) : Except BridgeError Codec.Varnode :=
  if offset == Vex.offRAX then .ok .RAX
  else if offset == Vex.offRCX then .ok .RCX
  else if offset == Vex.offRDX then .ok .RDX
  else if offset == Vex.offRSI then .ok .RSI
  else if offset == Vex.offRDI then .ok .RDI
  else if offset == Vex.offR8  then .ok .R8
  else if offset == Vex.offR9  then .ok .R9
  else .error (.unsupportedGuestOffset offset 64)

mutual

def lowerExprC (e : EmitC) : Raw.Expr → Except BridgeError (Nat × Codec.Varnode × EmitC)
  | .const w v => do
    unless Vex.validWidth w do throw (.badWidth w)
    unless v < bitMod w do throw (.badConst w v)
    let bytes ← bitsToBytes w
    return (w, .k bytes v, e)
  | .get offset w => do
    let reg ← codecRegOfGet offset w
    let bytes ← bitsToBytes w
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.unary .COPY u reg))
  | .tmp id => do
    let some (_, b) := e.tmps.find? (·.1 == id) | throw (.undefinedTemp id)
    match b with
    | .val w off _ =>
      let bytes ← bitsToBytes w
      return (w, .u off bytes, e)
    | .ccNdepReg => throw .misusedCCNdep
    | .ccOpReg | .ccDep1Reg | .ccDep2Reg | .staleCCReg => throw .danglingLazyFlags
  | .op name args => lowerOpC e name args
  | .load endian w addrExpr => do
    unless endian == .le do throw .unsupportedEndian
    unless w == 8 do throw (.badWidth w)
    let (aw, aV, e) ← lowerExprC e addrExpr
    unless aw == 64 do throw (.typeMismatch 64 aw)
    let (u, e) := e.freshU 1
    return (8, u, e.addOp (.LOAD_RAM u aV))
  | .ite condExpr tExpr fExpr => do
    let (cw, cV, e) ← lowerExprC e condExpr
    unless cw == 1 do throw (.typeMismatch 1 cw)
    let (tw, tV, e) ← lowerExprC e tExpr
    let (fw, fV, e) ← lowerExprC e fExpr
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
      if isCCRegMarkerC e Vex.offCCOp .ccOpReg opE &&
         isCCRegMarkerC e Vex.offCCDep1 .ccDep1Reg d1E &&
         isCCRegMarkerC e Vex.offCCDep2 .ccDep2Reg d2E &&
         isCCRegMarkerC e Vex.offCCNdep .ccNdepReg ndE then
        unless e.pending.isEmpty do throw .danglingLazyFlags
        let (u8, e) ← e.emitArchCond cond
        return (64, u8, e)
      else if let some opCode := isConstVal opE 64 then
        unless isCCRegMarkerC e Vex.offCCNdep .ccNdepReg ndE do throw .misusedCCNdep
        let (w1, u1, e) ← lowerExprC e d1E
        unless w1 == 64 do throw (.typeMismatch 64 w1)
        let (w2, u2, e) ← lowerExprC e d2E
        unless w2 == 64 do throw (.typeMismatch 64 w2)
        let (u8, e) ← e.emitLazyCond cond opCode u1 u2
        return (64, u8, e)
      else
        throw (.unsupportedCCall callee retWidth 5)
    | _ => throw (.unsupportedCCall callee retWidth args.length)
  | .opaque tag _ => .error (.opaqueNode tag)

def lowerOpC (e : EmitC) (name : String) (args : List Raw.Expr) :
    Except BridgeError (Nat × Codec.Varnode × EmitC) :=
  match name, args with
  | "Iop_1Uto8", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 1 do throw (.typeMismatch 1 w)
    return (8, v, e)
  | "Iop_1Uto32", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 1 do throw (.typeMismatch 1 w)
    let (u, e) := e.freshU 4
    return (32, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_1Uto64", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 1 do throw (.typeMismatch 1 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_8Uto32", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 8 do throw (.typeMismatch 8 w)
    let (u, e) := e.freshU 4
    return (32, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_8Uto64", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 8 do throw (.typeMismatch 8 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_8Sto32", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 8 do throw (.typeMismatch 8 w)
    let (u, e) := e.freshU 4
    return (32, u, e.addOp (.unary .INT_SEXT u v))
  | "Iop_8Sto64", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 8 do throw (.typeMismatch 8 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_SEXT u v))
  | "Iop_32Uto64", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 32 do throw (.typeMismatch 32 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_ZEXT u v))
  | "Iop_32Sto64", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 32 do throw (.typeMismatch 32 w)
    let (u, e) := e.freshU 8
    return (64, u, e.addOp (.unary .INT_SEXT u v))
  | "Iop_64to32", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (u, e) := e.emitTrunc64to32 v
    return (32, u, e)
  | "Iop_64to8", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (u, e) := e.emitTrunc64to8 v
    return (8, u, e)
  | "Iop_32to8", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 32 do throw (.typeMismatch 32 w)
    let (u8, e) := e.freshU 8
    let e := e.addOp (.unary .INT_ZEXT u8 v)
    let (u1, e) := e.emitTrunc64to8 u8
    return (8, u1, e)
  | "Iop_64to1", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 64 do throw (.typeMismatch 64 w)
    let (uBit, e) := e.freshU 8
    let (uRes, e) := e.freshU 1
    let e := e.addOps [.binary .INT_AND uBit v (.k 8 1), .binary .INT_NOTEQUAL uRes uBit (.k 8 0)]
    return (1, uRes, e)
  | "Iop_32to1", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 32 do throw (.typeMismatch 32 w)
    let (uBit, e) := e.freshU 4
    let (uRes, e) := e.freshU 1
    let e := e.addOps [.binary .INT_AND uBit v (.k 4 1), .binary .INT_NOTEQUAL uRes uBit (.k 4 0)]
    return (1, uRes, e)
  | "Iop_Not1", [a] => do
    let (w, v, e) ← lowerExprC e a
    unless w == 1 do throw (.typeMismatch 1 w)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.unary .BOOL_NEGATE u v))
  | "Iop_Add8", [a, b] | "Iop_Add32", [a, b] | "Iop_Add64", [a, b] => do
    let w := if name == "Iop_Add8" then 8 else if name == "Iop_Add32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_ADD u va vb))
  | "Iop_Sub8", [a, b] | "Iop_Sub32", [a, b] | "Iop_Sub64", [a, b] => do
    let w := if name == "Iop_Sub8" then 8 else if name == "Iop_Sub32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_SUB u va vb))
  | "Iop_Mul8", [a, b] | "Iop_Mul32", [a, b] | "Iop_Mul64", [a, b] => do
    let w := if name == "Iop_Mul8" then 8 else if name == "Iop_Mul32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_MULT u va vb))
  | "Iop_And8", [a, b] | "Iop_And32", [a, b] | "Iop_And64", [a, b] => do
    let w := if name == "Iop_And8" then 8 else if name == "Iop_And32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_AND u va vb))
  | "Iop_Or8", [a, b] | "Iop_Or32", [a, b] | "Iop_Or64", [a, b] => do
    let w := if name == "Iop_Or8" then 8 else if name == "Iop_Or32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_OR u va vb))
  | "Iop_Xor8", [a, b] | "Iop_Xor32", [a, b] | "Iop_Xor64", [a, b] => do
    let w := if name == "Iop_Xor8" then 8 else if name == "Iop_Xor32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_XOR u va vb))
  | "Iop_Shr8", [a, b] | "Iop_Shr32", [a, b] | "Iop_Shr64", [a, b] => do
    let w := if name == "Iop_Shr8" then 8 else if name == "Iop_Shr32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == 8 do throw (.typeMismatch w wa)
    let some ub := provedUpperBound e.tmps b | throw (.unboundedShift w)
    unless ub ≤ w do throw (.unboundedShift w)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_RIGHT u va vb))
  | "Iop_Shl8", [a, b] | "Iop_Shl32", [a, b] | "Iop_Shl64", [a, b] => do
    let w := if name == "Iop_Shl8" then 8 else if name == "Iop_Shl32" then 32 else 64
    let bytes ← bitsToBytes w
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == 8 do throw (.typeMismatch w wa)
    let some ub := provedUpperBound e.tmps b | throw (.unboundedShift w)
    unless ub ≤ w do throw (.unboundedShift w)
    let (u, e) := e.freshU bytes
    return (w, u, e.addOp (.binary .INT_LEFT u va vb))
  | "Iop_CmpEQ8", [a, b] | "Iop_CmpEQ32", [a, b] | "Iop_CmpEQ64", [a, b] => do
    let w := if name == "Iop_CmpEQ8" then 8 else if name == "Iop_CmpEQ32" then 32 else 64
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.binary .INT_EQUAL u va vb))
  | "Iop_CmpNE8", [a, b] | "Iop_CmpNE32", [a, b] | "Iop_CmpNE64", [a, b] => do
    let w := if name == "Iop_CmpNE8" then 8 else if name == "Iop_CmpNE32" then 32 else 64
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.binary .INT_NOTEQUAL u va vb))
  | "Iop_CmpLT32U", [a, b] | "Iop_CmpLT64U", [a, b] => do
    let w := if name == "Iop_CmpLT32U" then 32 else 64
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.binary .INT_LESS u va vb))
  | "Iop_CmpLE64U", [a, b] => do
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == 64 && wb == 64 do throw (.typeMismatch 64 wa)
    let (uGt, e) := e.freshU 1
    let (uLe, e) := e.freshU 1
    let e := e.addOps [.binary .INT_LESS uGt vb va, .unary .BOOL_NEGATE uLe uGt]
    return (1, uLe, e)
  | "Iop_CmpLT32S", [a, b] | "Iop_CmpLT64S", [a, b] => do
    let w := if name == "Iop_CmpLT32S" then 32 else 64
    let (wa, va, e) ← lowerExprC e a
    let (wb, vb, e) ← lowerExprC e b
    unless wa == w && wb == w do throw (.typeMismatch w wa)
    let (u, e) := e.freshU 1
    return (1, u, e.addOp (.binary .INT_SLESS u va vb))
  | _, _ => .error (.unsupportedOp name args.length)

end

def supportedCodecCCOp (opCode : Nat) : Bool :=
  opCode == Vex.ccOpCopy || opCode == Vex.ccOpSubQ ||
  opCode == Vex.ccOpLogicB || opCode == Vex.ccOpLogicL || opCode == Vex.ccOpShrQ

def lowerStmtsC (types : List Nat) (blockEnd nextTarget : Nat) :
    List Raw.Stmt → EmitC → Except BridgeError EmitC
  | [], e => do
    unless e.pending.isEmpty do throw .danglingLazyFlags
    if nextTarget == blockEnd then return e
    else return e.addOp (.BRANCH nextTarget)
  | .mark .. :: rest, e => lowerStmtsC types blockEnd nextTarget rest e
  | .wrTmp id expr :: rest, e => do
    let some declW := types[id]? | throw (.undeclaredTemp id)
    unless Vex.validWidth declW do throw (.badWidth declW)
    if (e.tmps.find? (·.1 == id)).isSome then throw (.redefinedTemp id)
    match expr with
    | .get off 64 =>
      if off == Vex.offCCOp then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        unless e.pending.isEmpty do throw .danglingLazyFlags
        lowerStmtsC types blockEnd nextTarget rest { e with tmps := (id, .ccOpReg) :: e.tmps }
      else if off == Vex.offCCDep1 then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        unless e.pending.isEmpty do throw .danglingLazyFlags
        lowerStmtsC types blockEnd nextTarget rest { e with tmps := (id, .ccDep1Reg) :: e.tmps }
      else if off == Vex.offCCDep2 then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        unless e.pending.isEmpty do throw .danglingLazyFlags
        lowerStmtsC types blockEnd nextTarget rest { e with tmps := (id, .ccDep2Reg) :: e.tmps }
      else if off == Vex.offCCNdep then
        unless declW == 64 do throw (.typeMismatch 64 declW)
        lowerStmtsC types blockEnd nextTarget rest { e with tmps := (id, .ccNdepReg) :: e.tmps }
      else
        let bound := provedUpperBound e.tmps expr
        let (w, v, e) ← lowerExprC e expr
        unless w == declW do throw (.typeMismatch declW w)
        let bytes ← bitsToBytes w
        let (u, e) := e.freshU bytes
        let offU := match u with | .u o _ => o | _ => 0
        lowerStmtsC types blockEnd nextTarget rest
          { (e.addOp (.unary .COPY u v)) with tmps := (id, .val w offU bound) :: e.tmps }
    | _ =>
      let bound := provedUpperBound e.tmps expr
      let (w, v, e) ← lowerExprC e expr
      unless w == declW do throw (.typeMismatch declW w)
      let bytes ← bitsToBytes w
      let (u, e) := e.freshU bytes
      let offU := match u with | .u o _ => o | _ => 0
      lowerStmtsC types blockEnd nextTarget rest
        { (e.addOp (.unary .COPY u v)) with tmps := (id, .val w offU bound) :: e.tmps }
  | .put offset expr :: rest, e => do
    if offset == Vex.offRIP then
      let some _ := isConstVal expr 64 | throw .indirectNext
      lowerStmtsC types blockEnd nextTarget rest e
    else if offset == Vex.offRSP then
      throw .unsupportedStackWrite
    else if offset == Vex.offCCOp then
      unless e.pending.isEmpty do throw .danglingLazyFlags
      let some opCode := isConstVal expr 64 | throw (.unsupportedFlagOp 999)
      unless supportedCodecCCOp opCode do throw (.unsupportedFlagOp opCode)
      lowerStmtsC types blockEnd nextTarget rest
        { e with tmps := invalidateCCMarkers e.tmps, pending := { op := some opCode } }
    else if offset == Vex.offCCDep1 then
      let some opCode := e.pending.op | throw .danglingLazyFlags
      unless e.pending.dep1.isNone do throw .danglingLazyFlags
      let (w, v, e) ← lowerExprC e expr
      unless w == 64 do throw (.typeMismatch 64 w)
      let (u1, e) := e.freshU 8
      let off1 := match u1 with | .u o _ => o | _ => 0
      let e := e.addOp (.unary .COPY u1 v)
      if opCode == Vex.ccOpCopy then
        let e ← e.commitFlags opCode u1 none
        lowerStmtsC types blockEnd nextTarget rest e
      else
        lowerStmtsC types blockEnd nextTarget rest
          { e with pending := { e.pending with dep1 := some off1 } }
    else if offset == Vex.offCCDep2 then
      let some opCode := e.pending.op | throw .danglingLazyFlags
      let some off1 := e.pending.dep1 | throw .danglingLazyFlags
      unless e.pending.dep2.isNone do throw .danglingLazyFlags
      let (w, v, e) ← lowerExprC e expr
      unless w == 64 do throw (.typeMismatch 64 w)
      let (u2, e) := e.freshU 8
      let e := e.addOp (.unary .COPY u2 v)
      let e ← e.commitFlags opCode (.u off1 8) (some u2)
      lowerStmtsC types blockEnd nextTarget rest e
    else
      let reg ← codecRegOfPut64 offset
      let (w, v, e) ← lowerExprC e expr
      unless w == 64 do throw (.typeMismatch 64 w)
      lowerStmtsC types blockEnd nextTarget rest (e.addOp (.unary .COPY reg v))
  | .store endian addrExpr valExpr :: rest, e => do
    unless endian == .le do throw .unsupportedEndian
    let (aw, aV, e) ← lowerExprC e addrExpr
    unless aw == 64 do throw (.typeMismatch 64 aw)
    let (vw, sV, e) ← lowerExprC e valExpr
    unless vw == 8 || vw == 64 do throw (.badWidth vw)
    lowerStmtsC types blockEnd nextTarget rest (e.addOp (.STORE_RAM aV sV))
  | [.exit guardExpr taken jk ipOff], e => do
    unless jk == "Ijk_Boring" && ipOff == Vex.offRIP do throw (.badExit jk ipOff)
    unless taken < bitMod 64 do throw (.pcOverflow taken)
    unless e.pending.isEmpty do throw .danglingLazyFlags
    let (gw, gV, e) ← lowerExprC e guardExpr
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

def ghidraCodecRetOps : List Codec.Op := [
  .LOAD_RAM .RIP .RSP,
  .binary .INT_ADD .RSP .RSP (.k 8 8),
  .RETURN .RIP
]

end VexToGhidra

/-- **UNCHECKED / INTERNAL**: Translate a single flat Valgrind VEX `Raw.Block` into a
`CodecBlockPacket`, preserving all true variable-length x86 `MarkSpan`s.
Does NOT perform whole-program duplicate-entry, named-entry (`put`/`helper`/`get`), or
split-RET internal-PC disjointness checks (a standalone block may target its own internal
split-RET PC, and arbitrary starting PCs in flattened output can land directly in a split
RET). Callers must use the checked whole-program entry point `vexToGhidraCodecPackets` at
the named codec entries. -/
def vexBlockToGhidraCodecPacket (b : Raw.Block) : Except BridgeError CodecBlockPacket := do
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
        instrs := [⟨b.address, rs.retLen, VexToGhidra.ghidraCodecRetOps⟩]
      }
    else
      let (bodyMarks, bodyLen) ← VexToGhidra.checkMarksStrict b.address body
      unless b.address + bodyLen == rs.retPc do
        throw (.nonContiguousMarks (b.address + bodyLen) rs.retPc)
      let e ← VexToGhidra.lowerStmtsC b.types rs.retPc rs.retPc body {}
      for id in [rs.tRsp, rs.tRet, rs.tNewRsp, rs.tRed] do
        if (e.tmps.find? (·.1 == id)).isSome then throw (.redefinedTemp id)
      return {
        entry := b.address
        bodyMarks := bodyMarks
        retMark? := some ⟨rs.retPc, rs.retLen⟩
        instrs := [
          ⟨b.address, bodyLen, e.ops⟩,
          ⟨rs.retPc, rs.retLen, VexToGhidra.ghidraCodecRetOps⟩
        ]
      }
  else if b.jumpKind == "Ijk_Boring" then
    let some nextTarget := VexToGhidra.isConstVal b.next 64 | throw .indirectNext
    let blockEnd := b.address + totalLen
    let e ← VexToGhidra.lowerStmtsC b.types blockEnd nextTarget b.statements {}
    return {
      entry := b.address
      bodyMarks := allMarks
      retMark? := none
      instrs := [⟨b.address, totalLen, e.ops⟩]
    }
  else
    throw (.badExit b.jumpKind b.ipOffset)

/-- Translate a complete Valgrind VEX program into explicit block-level `CodecBlockPacket`s.
Rejects empty programs, duplicate entries/PCs, non-flat IR, unbounded shifts, and any
program where a codec entry (`put`/`helper`/`get`) or source jump/fallthrough targets
an internal split-RET PC. -/
def vexToGhidraCodecPackets (blocks : List Raw.Block) :
    Except BridgeError (List CodecBlockPacket) := do
  if blocks.isEmpty then throw .emptyProgram
  checkDistinctNat (blocks.map (·.address))
  let packets ← blocks.mapM vexBlockToGhidraCodecPacket
  let flat := codecPacketsToInstrs packets
  checkDistinctNat (flat.map (·.pc))
  let internalRetPcs := packets.filterMap fun p => p.retMark?.map (·.pc)
  checkTargetsDisjoint internalRetPcs [Codec.Entry.put.pc, Codec.Entry.helper.pc, Codec.Entry.get.pc]
  checkBlocksTargetsDisjoint internalRetPcs blocks
  return packets

/-- Executable `Codec.Instr` projection of `vexToGhidraCodecPackets` (block-level
executable P-code group, distinct from a raw single-instruction x86 image). -/
def vexToGhidraCodec (blocks : List Raw.Block) : Except BridgeError (List Codec.Instr) :=
  (vexToGhidraCodecPackets blocks).map codecPacketsToInstrs

end Silmaril.Machine.Ghidra.Varint.VexGhidra
