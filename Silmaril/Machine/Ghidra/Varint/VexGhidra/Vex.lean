module

public import Silmaril.Machine.Ghidra.Varint.Codec.PCode

/-! # Real Valgrind LibVEX IRSB syntax, AMD64 guest state, and fail-closed interpreter

Models the concrete LibVEX IRSB AST emitted by `pyvex` (`ArchAMD64()`) on the
pinned SQLite varint machine bytes, preserving Harvard separation (immutable
IRSB code vs. separate mutable caller data `Codec.State`), AMD64 guest register
offsets and aliasing, lazy-flag `cc_op`/`cc_dep1`/`cc_dep2`/`cc_ndep` state
and `amd64g_calculate_condition`, little-endian loads/stores, and checked `RET`
abstract caller linkage. Fails closed outside the stated domain.
-/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

open Codec (Layout State)

inductive Endian where
  | le
  | be
  deriving DecidableEq, Repr

namespace Raw

inductive Expr where
  | const (width value : Nat)
  | get (offset width : Nat)
  | tmp (id : Nat)
  | op (name : String) (args : List Expr)
  | load (endian : Endian) (width : Nat) (addr : Expr)
  | ite (cond ifTrue ifFalse : Expr)
  | ccall (callee : String) (retWidth : Nat) (args : List Expr)
  | opaque (tag text : String)
  deriving BEq, Repr

inductive Stmt where
  | mark (address length delta : Nat)
  | wrTmp (id : Nat) (value : Expr)
  | put (offset : Nat) (value : Expr)
  | store (endian : Endian) (addr value : Expr)
  | abiHint (base : Expr) (len : Nat) (nia : Expr)
  | exit (guard : Expr) (target : Nat) (jumpKind : String) (ipOffset : Nat)
  | opaque (tag text : String)
  deriving BEq, Repr

structure Block where
  address : Nat
  types : List Nat
  statements : List Stmt
  next : Expr
  jumpKind : String := "Ijk_Boring"
  ipOffset : Nat := 184
  deriving BEq, Repr

end Raw

/-- LibVEX AMD64 guest state offsets (verified against `archinfo==9.2.179`). -/
def offRAX : Nat := 16
def offRCX : Nat := 24
def offRDX : Nat := 32
def offRSP : Nat := 48
def offRSI : Nat := 64
def offRDI : Nat := 72
def offR8  : Nat := 80
def offR9  : Nat := 88
def offCCOp   : Nat := 144
def offCCDep1 : Nat := 152
def offCCDep2 : Nat := 160
def offCCNdep : Nat := 168
def offRIP    : Nat := 184

/-- LibVEX `AMD64G_CC_OP_*` lazy-flag operation codes (`VEX/priv/guest_amd64_defs.h`). -/
def ccOpCopy   : Nat := 0x00
def ccOpSubQ   : Nat := 0x08
def ccOpLogicB : Nat := 0x11
def ccOpLogicL : Nat := 0x13
def ccOpShrQ   : Nat := 0x24

/-- LibVEX `AMD64Condcode` values (`VEX/priv/guest_amd64_defs.h`). -/
def condO   : Nat := 0x0
def condNO  : Nat := 0x1
def condB   : Nat := 0x2
def condNB  : Nat := 0x3
def condZ   : Nat := 0x4
def condNZ  : Nat := 0x5
def condBE  : Nat := 0x6
def condNBE : Nat := 0x7
def condS   : Nat := 0x8
def condNS  : Nat := 0x9
def condP   : Nat := 0xa
def condNP  : Nat := 0xb

/-- Execution profile: register-only (no data RAM) vs. memory-backed caller RAM. -/
inductive Mode where
  | regOnly
  | withMemory
  deriving DecidableEq, Repr

inductive Fault where
  | mem (f : Codec.Fault)
  | badWidth (width : Nat)
  | badConst (width value : Nat)
  | badGuestAccess (offset width : Nat)
  | unsupportedRipRead
  | unsupportedIndirectRip
  | unsupportedStackWrite
  | unsupportedEndian
  | unsupportedMemoryOp
  | unsupportedOp (name : String) (arity : Nat)
  | unsupportedCCall (callee : String) (retWidth arity : Nat)
  | unsupportedFlagOp (ccOp : Nat)
  | unsupportedCondCode (cond : Nat)
  | shiftOutOfRange (width amount : Nat)
  | undefinedTemp (id : Nat)
  | undeclaredTemp (id : Nat)
  | redefinedTemp (id : Nat)
  | typeMismatch (expected actual : Nat)
  | badMark (addr len delta : Nat)
  | badExit (jumpKind : String) (ipOffset : Nat)
  | nonFinalExit
  | badRet
  | badNext
  | opaqueNode (tag : String)
  | badPC (pc : Nat)
  | exhausted
  deriving DecidableEq, Repr

def bitMod (bits : Nat) : Nat := 2 ^ bits

def validWidth (w : Nat) : Bool := w == 1 || w == 8 || w == 32 || w == 64

/-- Architectural flags extracted from VEX lazy-flag state. -/
structure Flags where
  cf : Bool := false
  pf : Bool := false
  zf : Bool := false
  sf : Bool := false
  of_ : Bool := false
  deriving DecidableEq, Repr

/-- Pack architectural flags into the `AMD64G_CC_OP_COPY` RFLAGS bit layout:
bit 0 = CF, bit 2 = PF, bit 6 = ZF, bit 7 = SF, bit 11 = OF. -/
def Flags.pack (f : Flags) : Nat :=
  (if f.cf then 1 else 0) +
  (if f.pf then 4 else 0) +
  (if f.zf then 64 else 0) +
  (if f.sf then 128 else 0) +
  (if f.of_ then 2048 else 0)

def parity8 (v : Nat) : Bool :=
  ((BitVec.ofNat 8 v).cpop.toNat &&& 1) == 0

/-- Evaluate LibVEX lazy-flag state `(ccOp, ccDep1, ccDep2)` into architectural flags. -/
def evalFlags (ccOp dep1 dep2 : Nat) : Except Fault Flags :=
  if ccOp == ccOpCopy then
    .ok {
      cf  := (dep1 &&& 1) != 0
      pf  := ((dep1 / 4) &&& 1) != 0
      zf  := ((dep1 / 64) &&& 1) != 0
      sf  := ((dep1 / 128) &&& 1) != 0
      of_ := ((dep1 / 2048) &&& 1) != 0
    }
  else if ccOp == ccOpSubQ then
    let a := dep1 % bitMod 64
    let b := dep2 % bitMod 64
    let res := (a + bitMod 64 - b) % bitMod 64
    .ok {
      cf  := a < b
      pf  := parity8 (res % 256)
      zf  := res == 0
      sf  := (BitVec.ofNat 64 res).toInt < 0
      of_ := (BitVec.ofNat 64 a).ssubOverflow (BitVec.ofNat 64 b)
    }
  else if ccOp == ccOpLogicB then
    let v := dep1 % 256
    .ok {
      cf  := false
      pf  := parity8 v
      zf  := v == 0
      sf  := (BitVec.ofNat 8 v).toInt < 0
      of_ := false
    }
  else if ccOp == ccOpLogicL then
    let v := dep1 % bitMod 32
    .ok {
      cf  := false
      pf  := parity8 (v % 256)
      zf  := v == 0
      sf  := (BitVec.ofNat 32 v).toInt < 0
      of_ := false
    }
  else if ccOp == ccOpShrQ then
    let res := dep1 % bitMod 64
    let prev := dep2 % bitMod 64
    .ok {
      cf  := (prev &&& 1) != 0
      pf  := parity8 (res % 256)
      zf  := res == 0
      sf  := (BitVec.ofNat 64 res).toInt < 0
      of_ := (((res ^^^ prev) / bitMod 63) &&& 1) != 0
    }
  else
    .error (.unsupportedFlagOp ccOp)

def evalCondCode (cond : Nat) (f : Flags) : Except Fault Bool :=
  if cond == condO then .ok f.of_
  else if cond == condNO then .ok (!f.of_)
  else if cond == condB then .ok f.cf
  else if cond == condNB then .ok (!f.cf)
  else if cond == condZ then .ok f.zf
  else if cond == condNZ then .ok (!f.zf)
  else if cond == condBE then .ok (f.cf || f.zf)
  else if cond == condNBE then .ok (!(f.cf || f.zf))
  else if cond == condS then .ok f.sf
  else if cond == condNS then .ok (!f.sf)
  else if cond == condP then .ok f.pf
  else if cond == condNP then .ok (!f.pf)
  else .error (.unsupportedCondCode cond)

/-- Concrete AMD64 LibVEX guest state (unsigned 64-bit register words). -/
structure Guest where
  rax : Nat := 0
  rcx : Nat := 0
  rdx : Nat := 0
  rsp : Nat := 0
  rsi : Nat := 0
  rdi : Nat := 0
  r8  : Nat := 0
  r9  : Nat := 0
  ccOp : Nat := 0
  ccDep1 : Nat := 0
  ccDep2 : Nat := 0
  ccNdep : Nat := 0
  rip : Nat := 0
  deriving DecidableEq, Repr

/-- Read a guest register or checked little-endian low sub-register slice.
Fails closed on RIP reads, high-byte slices (e.g. AH), or unknown offsets. -/
def Guest.read (g : Guest) (offset width : Nat) : Except Fault Nat :=
  if offset == offRIP then .error .unsupportedRipRead
  else if width == 64 then
    if offset == offRAX then .ok g.rax
    else if offset == offRCX then .ok g.rcx
    else if offset == offRDX then .ok g.rdx
    else if offset == offRSP then .ok g.rsp
    else if offset == offRSI then .ok g.rsi
    else if offset == offRDI then .ok g.rdi
    else if offset == offR8 then .ok g.r8
    else if offset == offR9 then .ok g.r9
    else if offset == offCCOp then .ok g.ccOp
    else if offset == offCCDep1 then .ok g.ccDep1
    else if offset == offCCDep2 then .ok g.ccDep2
    else if offset == offCCNdep then .ok g.ccNdep
    else .error (.badGuestAccess offset width)
  else if width == 32 then
    if offset == offRAX then .ok (g.rax % bitMod 32)
    else if offset == offRCX then .ok (g.rcx % bitMod 32)
    else if offset == offRDX then .ok (g.rdx % bitMod 32)
    else if offset == offRSI then .ok (g.rsi % bitMod 32)
    else if offset == offR8 then .ok (g.r8 % bitMod 32)
    else if offset == offR9 then .ok (g.r9 % bitMod 32)
    else .error (.badGuestAccess offset width)
  else if width == 8 then
    if offset == offRAX then .ok (g.rax % 256)
    else if offset == offRCX then .ok (g.rcx % 256)
    else if offset == offRDX then .ok (g.rdx % 256)
    else if offset == offRSI then .ok (g.rsi % 256)
    else if offset == offR8 then .ok (g.r8 % 256)
    else .error (.badGuestAccess offset width)
  else
    .error (.badGuestAccess offset width)

/-- Write a 64-bit guest slot. RSP writes are forbidden outside the checked RET suffix. -/
def Guest.write (g : Guest) (offset width val : Nat) : Except Fault Guest :=
  if offset == offRSP then .error .unsupportedStackWrite
  else if width != 64 then .error (.badGuestAccess offset width)
  else if offset == offRAX then .ok { g with rax := val }
  else if offset == offRCX then .ok { g with rcx := val }
  else if offset == offRDX then .ok { g with rdx := val }
  else if offset == offRSI then .ok { g with rsi := val }
  else if offset == offRDI then .ok { g with rdi := val }
  else if offset == offR8 then .ok { g with r8 := val }
  else if offset == offR9 then .ok { g with r9 := val }
  else if offset == offCCOp then .ok { g with ccOp := val }
  else if offset == offCCDep1 then .ok { g with ccDep1 := val }
  else if offset == offCCDep2 then .ok { g with ccDep2 := val }
  else if offset == offCCNdep then .ok { g with ccNdep := val }
  else if offset == offRIP then .ok { g with rip := val }
  else .error (.badGuestAccess offset width)

abbrev TempEnv := List (Nat × Nat × Nat)

def lookupTemp (env : TempEnv) (id : Nat) : Except Fault (Nat × Nat) :=
  match env.find? (·.1 == id) with
  | some (_, w, v) => .ok (w, v)
  | none => .error (.undefinedTemp id)

/-- Evaluate a real LibVEX IROp with exact LibVEX operand type checks. -/
def evalOp (name : String) (args : List (Nat × Nat)) : Except Fault (Nat × Nat) :=
  match args with
  | [(1, a)] =>
    match name with
    | "Iop_1Uto8" => .ok (8, a % 2)
    | "Iop_1Uto32" => .ok (32, a % 2)
    | "Iop_1Uto64" => .ok (64, a % 2)
    | "Iop_Not1" => .ok (1, if a % 2 == 0 then 1 else 0)
    | _ => .error (.unsupportedOp name 1)
  | [(8, a)] =>
    match name with
    | "Iop_8Uto32" => .ok (32, a % 256)
    | "Iop_8Uto64" => .ok (64, a % 256)
    | "Iop_8Sto32" => .ok (32, if a < 128 then a else bitMod 32 - 256 + a)
    | "Iop_8Sto64" => .ok (64, if a < 128 then a else bitMod 64 - 256 + a)
    | _ => .error (.unsupportedOp name 1)
  | [(32, a)] =>
    match name with
    | "Iop_32Uto64" => .ok (64, a % bitMod 32)
    | "Iop_32Sto64" => .ok (64, if a < bitMod 31 then a else bitMod 64 - bitMod 32 + a)
    | "Iop_32to8" => .ok (8, a % 256)
    | "Iop_32to1" => .ok (1, a % 2)
    | _ => .error (.unsupportedOp name 1)
  | [(64, a)] =>
    match name with
    | "Iop_Not64" => .ok (64, (a &&& (bitMod 64 - 1)) ^^^ (bitMod 64 - 1))
    | "Iop_64to32" => .ok (32, a % bitMod 32)
    | "Iop_64to8" => .ok (8, a % 256)
    | "Iop_64to1" => .ok (1, a % 2)
    | _ => .error (.unsupportedOp name 1)
  | [(8, a), (8, b)] =>
    match name with
    | "Iop_Add8" => .ok (8, (a + b) % 256)
    | "Iop_Sub8" => .ok (8, (a + 256 - b) % 256)
    | "Iop_Mul8" => .ok (8, (a * b) % 256)
    | "Iop_And8" => .ok (8, a &&& b)
    | "Iop_Or8" => .ok (8, a ||| b)
    | "Iop_Xor8" => .ok (8, a ^^^ b)
    | "Iop_Shr8" => if b < 8 then .ok (8, a / 2 ^ b) else .error (.shiftOutOfRange 8 b)
    | "Iop_Shl8" => if b < 8 then .ok (8, (a * 2 ^ b) % 256) else .error (.shiftOutOfRange 8 b)
    | "Iop_CmpEQ8" => .ok (1, if a == b then 1 else 0)
    | "Iop_CmpNE8" => .ok (1, if a == b then 0 else 1)
    | _ => .error (.unsupportedOp name 2)
  | [(32, a), (32, b)] =>
    match name with
    | "Iop_Add32" => .ok (32, (a + b) % bitMod 32)
    | "Iop_Sub32" => .ok (32, (a + bitMod 32 - b) % bitMod 32)
    | "Iop_Mul32" => .ok (32, (a * b) % bitMod 32)
    | "Iop_And32" => .ok (32, a &&& b)
    | "Iop_Or32" => .ok (32, a ||| b)
    | "Iop_Xor32" => .ok (32, a ^^^ b)
    | "Iop_CmpEQ32" => .ok (1, if a == b then 1 else 0)
    | "Iop_CmpNE32" => .ok (1, if a == b then 0 else 1)
    | "Iop_CmpLT32U" => .ok (1, if a < b then 1 else 0)
    | "Iop_CmpLT32S" =>
      .ok (1, if (BitVec.ofNat 32 a).toInt < (BitVec.ofNat 32 b).toInt then 1 else 0)
    | _ => .error (.unsupportedOp name 2)
  | [(32, a), (8, b)] =>
    match name with
    | "Iop_Shr32" => if b < 32 then .ok (32, a / 2 ^ b) else .error (.shiftOutOfRange 32 b)
    | "Iop_Shl32" => if b < 32 then .ok (32, (a * 2 ^ b) % bitMod 32) else .error (.shiftOutOfRange 32 b)
    | _ => .error (.unsupportedOp name 2)
  | [(64, a), (64, b)] =>
    match name with
    | "Iop_Add64" => .ok (64, (a + b) % bitMod 64)
    | "Iop_Sub64" => .ok (64, (a + bitMod 64 - b) % bitMod 64)
    | "Iop_Mul64" => .ok (64, (a * b) % bitMod 64)
    | "Iop_And64" => .ok (64, a &&& b)
    | "Iop_Or64" => .ok (64, a ||| b)
    | "Iop_Xor64" => .ok (64, a ^^^ b)
    | "Iop_CmpEQ64" => .ok (1, if a == b then 1 else 0)
    | "Iop_CmpNE64" => .ok (1, if a == b then 0 else 1)
    | "Iop_CmpLT64U" => .ok (1, if a < b then 1 else 0)
    | "Iop_CmpLE64U" => .ok (1, if a ≤ b then 1 else 0)
    | "Iop_CmpLT64S" =>
      .ok (1, if (BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt then 1 else 0)
    | _ => .error (.unsupportedOp name 2)
  | [(64, a), (8, b)] =>
    match name with
    | "Iop_Shr64" => if b < 64 then .ok (64, a / 2 ^ b) else .error (.shiftOutOfRange 64 b)
    | "Iop_Shl64" => if b < 64 then .ok (64, (a * 2 ^ b) % bitMod 64) else .error (.shiftOutOfRange 64 b)
    | _ => .error (.unsupportedOp name 2)
  | _ => .error (.unsupportedOp name args.length)

def evalCCall (callee : String) (retWidth : Nat) (args : List (Nat × Nat)) :
    Except Fault (Nat × Nat) :=
  match callee, retWidth, args with
  | "amd64g_calculate_condition", 64,
      [(64, cond), (64, ccOp), (64, dep1), (64, dep2), (64, _ndep)] => do
    let f ← evalFlags ccOp dep1 dep2
    let b ← evalCondCode cond f
    return (64, if b then 1 else 0)
  | _, _, _ => .error (.unsupportedCCall callee retWidth args.length)

mutual

def evalExpr (mode : Mode) (l : Layout) (g : Guest) (env : TempEnv) (caller : State) :
    Raw.Expr → Except Fault (Nat × Nat × State)
  | .const w v =>
    if validWidth w then
      if v < bitMod w then .ok (w, v, caller) else .error (.badConst w v)
    else .error (.badWidth w)
  | .get offset w => do
    let v ← g.read offset w
    return (w, v, caller)
  | .tmp id => do
    let (w, v) ← lookupTemp env id
    return (w, v, caller)
  | .op name args => do
    let (vals, caller') ← evalExprList mode l g env caller args
    let (w, v) ← evalOp name vals
    return (w, v, caller')
  | .load endian w addrExpr => do
    unless endian == .le do throw .unsupportedEndian
    unless mode == .withMemory do throw .unsupportedMemoryOp
    unless w == 8 do throw (.badWidth w)
    let (aw, addr, caller') ← evalExpr mode l g env caller addrExpr
    unless aw == 64 do throw (.typeMismatch 64 aw)
    match Codec.load l caller' addr with
    | .ok (v, caller'') => .ok (8, v, caller'')
    | .error f => .error (.mem f)
  | .ite condExpr tExpr fExpr => do
    let (cw, cv, c1) ← evalExpr mode l g env caller condExpr
    unless cw == 1 do throw (.typeMismatch 1 cw)
    let (tw, tv, c2) ← evalExpr mode l g env c1 tExpr
    let (fw, fv, c3) ← evalExpr mode l g env c2 fExpr
    unless tw == fw do throw (.typeMismatch tw fw)
    return (tw, if cv == 1 then tv else fv, c3)
  | .ccall callee retWidth args => do
    let (vals, caller') ← evalExprList mode l g env caller args
    let (w, v) ← evalCCall callee retWidth vals
    return (w, v, caller')
  | .opaque tag _ => .error (.opaqueNode tag)

def evalExprList (mode : Mode) (l : Layout) (g : Guest) (env : TempEnv) (caller : State) :
    List Raw.Expr → Except Fault (List (Nat × Nat) × State)
  | [] => .ok ([], caller)
  | e :: rest => do
    let (w, v, c1) ← evalExpr mode l g env caller e
    let (vs, c2) ← evalExprList mode l g env c1 rest
    return ((w, v) :: vs, c2)

end

/-- Checked LibVEX `RET` suffix: `IMark(pc, len, 0); tRsp = GET:I64(rsp); tRet = LDle:I64(tRsp);
tNew = Add64(tRsp, 8); PUT(rsp) = tNew; tRed = Sub64(tNew, 128); AbiHint(tRed, 128, tRet)`. -/
structure RetSuffix where
  retPc : Nat
  retLen : Nat
  tRsp : Nat
  tRet : Nat
  tNewRsp : Nat
  tRed : Nat
  deriving DecidableEq, Repr

def matchRetSuffix : List Raw.Stmt → Option RetSuffix
  | [ .mark pc len 0,
      .wrTmp tRsp (.get 48 64),
      .wrTmp tRet (.load .le 64 (.tmp tRsp1)),
      .wrTmp tNewRsp (.op "Iop_Add64" [.tmp tRsp2, .const 64 8]),
      .put 48 (.tmp tNewRsp1),
      .wrTmp tRed (.op "Iop_Sub64" [.tmp tNewRsp2, .const 64 128]),
      .abiHint (.tmp tRed1) 128 (.tmp tRet1) ] =>
    if len > 0 && len ≤ 15 &&
       tRsp1 == tRsp && tRsp2 == tRsp &&
       tNewRsp1 == tNewRsp && tNewRsp2 == tNewRsp &&
       tRed1 == tRed && tRet1 == tRet &&
       tRsp != tRet && tRsp != tNewRsp && tRsp != tRed &&
       tRet != tNewRsp && tRet != tRed && tNewRsp != tRed
    then some ⟨pc, len, tRsp, tRet, tNewRsp, tRed⟩
    else none
  | _ => none

/-- Split a statement list into `(bodyStmts, some retSuffix)` if its final 7 statements
form a checked LibVEX `RET` suffix. -/
def splitRetSuffix (stmts : List Raw.Stmt) : List Raw.Stmt × Option RetSuffix :=
  let n := stmts.length
  if n < 7 then (stmts, none)
  else
    let body := stmts.take (n - 7)
    let tail := stmts.drop (n - 7)
    match matchRetSuffix tail with
    | some rs => (body, some rs)
    | none => (stmts, none)

inductive Flow where
  | next (pc : Nat) (guest : Guest) (caller : State)
  | done (guest : Guest) (caller : State)
  deriving DecidableEq, Repr

/-- Execute straight-line body statements and optional final `Exit`. -/
def execStmts (mode : Mode) (l : Layout) (types : List Nat) :
    List Raw.Stmt → Guest → TempEnv → State →
      Except Fault (Sum (Guest × TempEnv × State) Flow)
  | [], g, env, caller => .ok (.inl (g, env, caller))
  | .mark addr len delta :: rest, g, env, caller => do
    if delta != 0 || len == 0 || len > 15 || addr + len ≥ bitMod 64 then
      throw (.badMark addr len delta)
    execStmts mode l types rest g env caller
  | .wrTmp id expr :: rest, g, env, caller => do
    let some declW := types[id]? | throw (.undeclaredTemp id)
    unless validWidth declW do throw (.badWidth declW)
    if (env.find? (·.1 == id)).isSome then throw (.redefinedTemp id)
    let (w, v, caller') ← evalExpr mode l g env caller expr
    unless w == declW do throw (.typeMismatch declW w)
    execStmts mode l types rest g ((id, w, v) :: env) caller'
  | .put offset expr :: rest, g, env, caller => do
    if offset == offRIP then
      match expr with
      | .const 64 v =>
        if v < bitMod 64 then
          execStmts mode l types rest { g with rip := v } env caller
        else throw (.badConst 64 v)
      | _ => throw .unsupportedIndirectRip
    else
      let (w, v, caller') ← evalExpr mode l g env caller expr
      let g' ← g.write offset w v
      execStmts mode l types rest g' env caller'
  | .store endian addrExpr valExpr :: rest, g, env, caller => do
    unless endian == .le do throw .unsupportedEndian
    unless mode == .withMemory do throw .unsupportedMemoryOp
    let (aw, addr, c1) ← evalExpr mode l g env caller addrExpr
    unless aw == 64 do throw (.typeMismatch 64 aw)
    let (vw, val, c2) ← evalExpr mode l g env c1 valExpr
    unless vw == 8 || vw == 64 do throw (.badWidth vw)
    match Codec.store l c2 addr (vw / 8) val with
    | .ok c3 => execStmts mode l types rest g env c3
    | .error f => .error (.mem f)
  | [.exit guardExpr target jk ipOff], g, env, caller => do
    unless jk == "Ijk_Boring" && ipOff == offRIP do throw (.badExit jk ipOff)
    unless target < bitMod 64 do throw (.badConst 64 target)
    let (gw, gv, caller') ← evalExpr mode l g env caller guardExpr
    unless gw == 1 do throw (.typeMismatch 1 gw)
    if gv == 1 then
      .ok (.inr (.next target { g with rip := target } caller'))
    else
      .ok (.inl (g, env, caller'))
  | .exit .. :: _, _, _, _ => .error .nonFinalExit
  | .abiHint .. :: _, _, _, _ => .error .badRet
  | .opaque tag _ :: _, _, _, _ => .error (.opaqueNode tag)

def checkRetTemp (types : List Nat) (env : TempEnv) (id : Nat) : Except Fault Unit := do
  let some w := types[id]? | throw (.undeclaredTemp id)
  unless w == 64 do throw (.typeMismatch 64 w)
  if (env.find? (·.1 == id)).isSome then throw (.redefinedTemp id)

def checkRetTemps (types : List Nat) (env : TempEnv) (rs : RetSuffix) : Except Fault Unit := do
  checkRetTemp types env rs.tRsp
  checkRetTemp types env rs.tRet
  checkRetTemp types env rs.tNewRsp
  checkRetTemp types env rs.tRed

/-- **UNCHECKED / INTERNAL**: Execute a single LibVEX IRSB block.
This is an internal single-block stepping helper, NOT a standalone IRSB validator:
- It does not enforce LibVEX flatness, unused `types` validity, or contiguous `IMark` layout
  (those are enforced at translation time by `VexToGhidra.checkFlatVexBlock`).
- On `Ijk_Ret` blocks, after verifying the 7-statement `RET` suffix syntax and temp declarations,
  it erases the return-address pop and returns `.done g' caller'` directly (matching the caller
  return abstraction of the length/codec interpreters without modeling caller stack memory).
- Always invoke whole-program entry points (`Vex.runLength`, `Vex.invokeCodec`) on
  checked whole-program artifacts rather than calling `execBlock` at arbitrary PCs. -/
def execBlock (mode : Mode) (l : Layout) (b : Raw.Block) (g : Guest) (caller : State) :
    Except Fault Flow := do
  unless b.ipOffset == offRIP do throw (.badExit b.jumpKind b.ipOffset)
  if b.jumpKind == "Ijk_Ret" then
    let (body, some rs) := splitRetSuffix b.statements | throw .badRet
    let .tmp nextId := b.next | throw .badRet
    unless nextId == rs.tRet do throw .badRet
    match ← execStmts mode l b.types body g [] caller with
    | .inr flow => .ok flow
    | .inl (g', env', caller') => do
      checkRetTemps b.types env' rs
      return .done g' caller'
  else if b.jumpKind == "Ijk_Boring" then
    let .const 64 nextPC := b.next | throw .badNext
    unless nextPC < bitMod 64 do throw (.badConst 64 nextPC)
    match ← execStmts mode l b.types b.statements g [] caller with
    | .inr flow => .ok flow
    | .inl (g', _, caller') => .ok (.next nextPC { g' with rip := nextPC } caller')
  else
    throw (.badExit b.jumpKind b.ipOffset)

/-- Execute a list of LibVEX IRSB blocks. Fuel counts IRSB blocks executed. -/
def execute (mode : Mode) (blocks : List Raw.Block) (l : Layout) :
    Nat → Nat → Guest → State → Except Fault (Guest × State)
  | 0, _, _, _ => .error .exhausted
  | fuel + 1, pc, g, caller => do
    let some b := blocks.find? (·.address == pc) | throw (.badPC pc)
    match ← execBlock mode l b g caller with
    | .done final s => return (final, s)
    | .next addr g' s => execute mode blocks l fuel addr g' s

/-- Register-only length execution on a VEX program. Caller state is opaque and untouched. -/
def runLength {σ : Type} (blocks : List Raw.Block) (fuel : Nat) (x : UInt64) (caller : σ) :
    Except Fault (UInt64 × σ) := do
  let (g, _) ← execute .regOnly blocks {} fuel 0 { rdi := x.toNat } {}
  return ((g.rax % bitMod 32).toUInt64, caller)

/-- Codec invocation matching `Codec.Entry` and System V argument registers. -/
def initialCodec (entry : Codec.Entry) (l : Layout) (x : UInt64) : Guest :=
  { rdi := l.buffer
    rsi := if entry = .get then l.result else x.toNat
    rsp := l.rsp
    rip := entry.pc }

def returnedCodec (entry : Codec.Entry) (g : Guest) : UInt64 :=
  (g.rax % bitMod (if entry = .get then 8 else 32)).toUInt64

def invokeCodec (blocks : List Raw.Block) (entry : Codec.Entry) (l : Layout) (x : UInt64)
    (s : State) (fuel : Nat) : Except Fault (UInt64 × State) := do
  unless l.valid do throw (.mem .badLayout)
  let (g, final) ← execute .withMemory blocks l fuel entry.pc (initialCodec entry l x) s
  return (returnedCodec entry g, final)

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex
