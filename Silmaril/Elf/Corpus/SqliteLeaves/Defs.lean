module

public import Silmaril.X86.Ext.SymExec
public import Silmaril.X86.Decompile.Region
public import Silmaril.X86.Link.Abi.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Byte Word State MState Flags)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.X86.Ext (logicFlagsN)
open Silmaril.X86.Decompile (Region)
open Silmaril.X86.Link.Abi (Conv)

inductive Entry where
  | versionNumber | threadsafe | memRoundup
  deriving DecidableEq

def Entry.name : Entry → String
  | .versionNumber => "sqlite3_libversion_number"
  | .threadsafe => "sqlite3_threadsafe"
  | .memRoundup => "sqlite3MemRoundup"

def Entry.code : Entry → List Byte
  | .versionNumber => [0xb8, 0xb1, 0x99, 0x2e, 0, 0xc3]
  | .threadsafe => [0xb8, 1, 0, 0, 0, 0xc3]
  | .memRoundup => [0x8d, 0x47, 0x07, 0x83, 0xe0, 0xf8, 0xc3]

/-- A named function in an addressed region. The region address is relative to
the consumer's load bias. Relocation offsets are relative to the first region byte. -/
structure FunctionObject where
  name : String
  region : Region
  entryOffset : Nat
  abi : Conv
  relocationOffsets : List Nat

/-- This checker takes the function body to occupy the remainder of the region. -/
def FunctionObject.body (f : FunctionObject) : List Byte :=
  f.region.bytes.drop f.entryOffset

def FunctionObject.entry (f : FunctionObject) (bias : Word) : Word :=
  bias + BitVec.ofNat 64 (f.region.base + f.entryOffset)

/-- Untrusted identifiers offered to the per-function checker. -/
structure RuleRequest where
  ruleId : String
  contractId : String
  deriving DecidableEq

def Entry.request (e : Entry) : RuleRequest :=
  if e = .memRoundup then ⟨"lea-and-ret", "roundup8-logic-flags"⟩
  else ⟨"mov-imm32-ret", "constant-preserve-flags"⟩

def matchesEntry (f : FunctionObject) (e : Entry) : Bool :=
  decide (f.name = e.name ∧ f.abi = .sysv64 ∧ f.relocationOffsets = [] ∧
    f.region.base + f.region.bytes.length ≤ 2^47 ∧ f.body = e.code)

def findEntry (f : FunctionObject) : Option Entry :=
  [.versionNumber, .threadsafe, .memRoundup].find? (matchesEntry f)

/-- Search for the supported rule and contract for this function object. -/
def search (f : FunctionObject) : Option RuleRequest :=
  (findEntry f).map Entry.request

/-- Check a proposed rule and contract against the same object. Success names
the internal contract, which determines the execution proof. -/
def check (f : FunctionObject) (request : RuleRequest) : Option Entry :=
  (findEntry f).filter (fun e => decide (e.request = request))

/-- SysV entry stack for a frame-free leaf, with a nonwrapping pop in the lower
canonical address range. The model reads the return word little-endian. -/
structure CallReady (m : MState) (exit : Word) : Prop where
  aligned : (m.core.read .rsp).toNat % 16 = 8
  stackFits : (m.core.read .rsp).toNat + 8 < 2^47
  exitFits : exit.toNat < 2^47
  returnSlot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])

instance (m : MState) (exit : Word) : Decidable (CallReady m exit) :=
  decidable_of_iff
    ((m.core.read .rsp).toNat % 16 = 8 ∧ (m.core.read .rsp).toNat + 8 < 2^47 ∧
      exit.toNat < 2^47 ∧
      m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit]))
    ⟨fun ⟨a, s, e, r⟩ => ⟨a, s, e, r⟩, fun h => ⟨h.aligned, h.stackFits, h.exitFits, h.returnSlot⟩⟩

/-- The register-only value expression projected from a decoded LEA/AND/RET leaf. -/
structure RoundupExpr where
  addend : BitVec 32
  mask : BitVec 32
  deriving DecidableEq

def RoundupExpr.eval (expr : RoundupExpr) (x : BitVec 32) : BitVec 32 :=
  (x + expr.addend) &&& expr.mask

/-- Lift only the operand form used by the rounding leaf. The existing decoder
checks the encodings and consumes the complete span. -/
def liftRoundup (f : FunctionObject) : Option RoundupExpr :=
  let code := f.body
  match Silmaril.X86.Ext.decodeAll code.length code with
  | some [.lea .d .rax addr, .aluI8 .d .and (.reg .rax) mask, .ret] =>
    if addr.base = .reg .rdi ∧ addr.index = none then
      some ⟨addr.disp, mask.signExtend 32⟩
    else none
  | _ => none

/-- Total machine result. The signed allocation-size interpretation is bounded
separately because the x86 add in LEA is modular. -/
def roundup8 (x : BitVec 32) : BitVec 32 := ((x + 7#32) >>> 3) <<< 3

def Entry.result (e : Entry) (s : State) : BitVec 32 :=
  match e with
  | .versionNumber => 3054001
  | .threadsafe => 1
  | .memRoundup => roundup8 ((s.read .rdi).setWidth 32)

def Entry.flags (e : Entry) (s : State) : Flags :=
  match e with
  | .memRoundup => logicFlagsN (e.result s)
  | _ => s.flags

/-- Full final state in the named machine model. Only RAX, RSP, RIP and the
specified flags can change. In particular, the memory object and FS base are preserved. -/
def Entry.final (e : Entry) (m : MState) (exit : Word) : MState :=
  ⟨{ ((m.core.write .rax ((e.result m.core).setWidth 64)).write .rsp
        (m.core.read .rsp + 8#64)) with rip := exit, flags := e.flags m.core }, m.memory⟩

end Silmaril.Elf.Corpus.SqliteLeaves
