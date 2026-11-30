module

public import Silmaril.Machine.Lemon.Compilation.Defs
public import Silmaril.Formats.Lemon.Reader.Defs
public import Silmaril.Formats.Lemon.Table.Construction.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Push.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Defs
public import Silmaril.Crypto.SHA256

/-! The standalone default SQLite Lemon engine on Linux x86-64 SysV. -/
@[expose] public section
namespace Silmaril.Machine.SQLite.Parser.Lemon

open Silmaril.X86 (Word Byte)
open Silmaril.X86.Sse9 (XState)
open Silmaril.Formats.Lemon.Runtime (Input Event Handler)
open Silmaril.Formats.Lemon.Runtime.Memory (Layout)
open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Runtime
open Silmaril.Formats.ELF
open Silmaril.Machine.Link
open Silmaril.Machine.Lemon
open Silmaril.Machine.Lemon.Compilation (Spec Entries StackEntries)
open Silmaril.Machine.SystemV.Abi.Ffi (bytesOfNat)

namespace Pin

def revision : String := "1e4e45df2465b56feeccc75f413be502768f95a9"

def parseDigest : List UInt8 :=
  [0xd8, 0x3c, 0x86, 0xda, 0x96, 0x83, 0x30, 0xfa, 0x65, 0x3a, 0xec, 0x1f, 0xae, 0x9f, 0x8b, 0xb9,
   0x91, 0xed, 0x5e, 0x50, 0x83, 0xf0, 0xa4, 0xa4, 0xef, 0xf4, 0xf4, 0xa3, 0x88, 0xe0, 0xef, 0xd0]

def configuration := Silmaril.Formats.Sqlite.Grammar.Lemon.defaultConfiguration

end Pin

def layout : Layout where
  pointerBits := 64
  allocSizeBits := 64
  convention := "sysv64"
  objectSize := 1232
  objectAlign := 8
  entrySize := 24
  entryAlign := 8
  capacity := 50
  inlineOffset := 32
  topPtr := ⟨0, 8⟩
  context := some ⟨8, 8⟩
  endPtr := ⟨16, 8⟩
  basePtr := ⟨24, 8⟩
  extra := none
  control := ⟨0, 2⟩
  major := ⟨2, 2⟩
  minor := ⟨8, 16⟩
  heapAPI := true
  nullFree := false

/-- The normalized source automaton and the packed generated arrays have
different roles. The rule arrays give the runtime-to-source action indices. -/
structure Tables where
  automaton : Automaton
  numbering : Numbering
  runtime : Silmaril.Formats.Lemon.Table.Runtime.Tables
  packed : Packed
  lhs : Array Nat
  rhs : Array Int
  fallback : Array Nat

def Tables.FromSource (tables : Tables) (parseY : String) : Prop :=
  Silmaril.Crypto.SHA256.digest parseY.toUTF8.data.toList = Pin.parseDigest ∧
  ∃ source, Silmaril.Formats.Lemon.Source.read parseY = .ok source ∧
    construct source Pin.configuration = .ok tables.automaton ∧
    normalize tables.automaton tables.numbering = .ok tables.runtime

def Tables.PackedAgrees (tables : Tables) : Prop :=
  let t := tables.runtime
  let p := tables.packed
  let keys := tables.numbering.symbols
  t.rows.size = 867 ∧ t.rules.size = 412 ∧ t.retained.size = 600 ∧
  t.retained[0]? = some 0 ∧ keys[0]? = some (.terminal .eof) ∧
  t.wildcard = some "ANY" ∧ t.codes[Key.terminal (.token "ANY")]? = some 102 ∧
  p.defaults.size = t.retained.size ∧ p.shifts.size = t.retained.size ∧
  p.gotos.size ≤ t.retained.size ∧ tables.fallback.size = 187 ∧
  tables.lhs.size = t.rules.size ∧ tables.rhs.size = t.rules.size ∧
  (∀ (i : Nat) (rule : RuleId), t.rules[i]? = some rule →
    ∃ production ∈ tables.automaton.grammar.rules,
      production.id = rule ∧ tables.lhs[i]? = t.codes[Key.nonterminal production.lhs]? ∧
      tables.rhs[i]? = some (-(production.rhs.size : Int))) ∧
  (∀ code < tables.fallback.size,
    ∃ input, keys[code]? = some (.terminal input) ∧
      tables.fallback[code]? = some (match input with
        | .eof => 0
        | .token name =>
          ((t.fallback.lookup name).bind (fun next => t.codes[Key.terminal (.token next)]?)).getD 0)) ∧
  ∀ (i state : Nat), t.retained[i]? = some state →
    ∃ row, t.rows[state]?.join = some row ∧ p.defaults[i]?.bind t.decode = some row.default ∧
      ∀ (code : Nat) (key : Key), keys[code]? = some key →
        let slot := match key with
          | .terminal _ => p.terminalSlot i code
          | .nonterminal _ => p.gotoSlot i code
        (slot.bind t.decode = t.direct state key) ∧ slot.isSome = (t.direct state key).isSome

def Tables.control (tables : Tables) : PushControl → Option Nat
  | .lookup (.state state) => tables.runtime.retained.idxOf? state
  | .lookup (.pending rule) =>
    (tables.runtime.rules.idxOf? rule).map (· + (tables.runtime.rows.size + tables.runtime.rules.size + 3))
  | .accept => some (tables.runtime.rows.size + tables.runtime.rules.size + 1)
  | .invalid => none

def Tables.query (tables : Tables) (code : BitVec 32) : Option (BitVec 32) :=
  tables.fallback[code.toNat]?.map (BitVec.ofNat 32)

def name (text : String) : NameBytes :=
  text.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat

def exportName : Compilation.Method → NameBytes
  | .init => name "sqlite3ParserInit"
  | .alloc => name "sqlite3ParserAlloc"
  | .push => name "sqlite3Parser"
  | .finalize => name "sqlite3ParserFinalize"
  | .free => name "sqlite3ParserFree"
  | .fallback => name "sqlite3ParserFallback"

/-- Separate the object bytes, placement and import valuation from inferred
symbol names. A reproducible build receipt can identify the exact input bytes. -/
structure Artifact where
  bytes : Bytes
  digest : List UInt8
  object : ObjectFile
  slot : Nat
  placement : Unit.Placement
  imports : Unit.Valuation
  sections : Contract.Image
  image : Contract.Image
  entries : Entries
  stack : StackEntries

def Artifact.Symbol (a : Artifact) (symbol : NameBytes) (binding kind : Nat)
    (address size : Nat) : Prop :=
  ∃ s ∈ a.object.symbols, s.name = symbol ∧ s.binding = binding ∧ s.kind = kind ∧
    0 < s.raw.sectionIndex ∧ s.raw.sectionIndex < 0xff00 ∧
    0 < size ∧ s.raw.size = size ∧ Unit.localValue a.object a.placement s = some address

def Artifact.Code (a : Artifact) (symbol : NameBytes) (binding : Nat) (entry : Word) : Prop :=
  ∃ size, a.Symbol symbol binding 2 entry.toNat size ∧ Native.executable a.sections entry.toNat

def Artifact.ArrayAt (a : Artifact) (symbol : String) (data : List UInt8) : Prop :=
  ∃ addr, a.Symbol (name symbol) 0 1 addr data.length ∧
    ∀ (i : Nat) byte, data[i]? = some byte →
      FnSpec.ContainsM a.sections (addr + i) (BitVec.ofNat 8 byte.toNat) 2

def encodeArray (bits : Nat) (signed : Bool) (data : List Int) (bytes : List UInt8) : Prop :=
  (∀ x ∈ data, if signed then -(2 ^ (bits - 1) : Int) ≤ x ∧ x < 2 ^ (bits - 1)
    else 0 ≤ x ∧ x < 2 ^ bits) ∧
  bytes = data.flatMap (fun x => bytesOfNat (x % (2 ^ bits)).toNat 0 (bits / 8))

def Artifact.Arrays (a : Artifact) (tables : Tables) : Prop :=
  let arrays : List (String × Nat × Bool × List Int) :=
      [("yy_action", 16, false, tables.packed.actions.toList.map Int.ofNat),
       ("yy_lookahead", 16, false, tables.packed.tags.toList.map Int.ofNat),
       ("yy_shift_ofst", 16, false, tables.packed.shifts.toList),
       ("yy_reduce_ofst", 16, true, tables.packed.gotos.toList),
       ("yy_default", 16, false, tables.packed.defaults.toList.map Int.ofNat),
       ("yyRuleInfoLhs", 16, false, tables.lhs.toList.map Int.ofNat),
       ("yyRuleInfoNRhs", 8, true, tables.rhs.toList),
       ("yyFallback", 16, false, tables.fallback.toList.map Int.ofNat)]
  ∀ row ∈ arrays,
    let (symbol, bits, signed, data) := row
    ∃ bytes, encodeArray bits signed data bytes ∧ a.ArrayAt symbol bytes

def Artifact.Bound (a : Artifact) (tables : Tables) : Prop :=
  Silmaril.Crypto.SHA256.digest (a.bytes.toList.map (fun b => UInt8.ofNat b.toNat)) = a.digest ∧
  readObject a.bytes = some a.object ∧ Silmaril.X86.Linking.Relocation.accepts a.object.header = true ∧
  Contract.WellPlaced a.object a.placement ∧
  Unit.image a.object a.slot a.placement a.imports Silmaril.X86.Linking.Relocation.relocate =
    some a.sections ∧ Contract.Extends a.sections a.image ∧
  (∀ method, ∃ address, a.entries.address method = some address ∧ a.Code (exportName method) 1 address) ∧
  a.Code (name "parserStackSizeLimit") 0 a.stack.limit ∧
  a.Code (name "parserStackRealloc") 0 a.stack.resize ∧
  a.Code (name "parserStackFree") 0 a.stack.free ∧
  ([a.entries.init, a.entries.push, a.entries.finalize, a.stack.limit, a.stack.resize, a.stack.free] ++
    (a.entries.heap.toList.flatMap fun (alloc, free) => [alloc, free]) ++ a.entries.fallback.toList).Nodup ∧
  a.Arrays tables

/-- A static ELF validator can supply the linked image and the actual import
valuation. Startup must still establish the memory and call preconditions. -/
def Artifact.InExecutable (a : Artifact) (inputs : List Bytes) (exe : Bytes)
    (witness : Validate.Witness) : Prop :=
  Validate.Validated inputs exe witness ∧ inputs[a.slot]? = some a.bytes ∧
  ∃ parsed, inputs.mapM readObject = some parsed ∧
    let prepared := Validate.prepare parsed witness.dropped
    prepared[a.slot]? = some a.object ∧ a.placement = Unit.restrict witness.layout a.slot ∧
    a.imports = Unit.globalValuation prepared witness.layout witness.absolute ∧
    Silmaril.X86.Linking.Relocation.link prepared witness.layout witness.absolute = some a.image

/-- Both the real EOF and the driver's synthetic semicolon can have length
zero. SQLite's error hook can still inspect text[0]. -/
structure Token where
  text : Word
  length : BitVec 32

def Token.readable (t : Token) (s : XState) : Prop :=
  0 < t.text.toNat ∧ t.text.toNat + max 1 t.length.toNat ≤ Native.userLimit ∧
  ∃ bytes, s.m.memory.readBytes t.text.toNat (max 1 t.length.toNat) = some bytes

inductive Value (V : Type) where
  | token (value : Token)
  | action (value : V)

abbrev Request (D : Type) := Compilation.Request Word Unit Key Token D
abbrev World (V D W : Type) := Compilation.State Word Unit PushControl Key (Value V) D W
abbrev Actions (V W O : Type) := Handler Word Unit PushControl Key RuleId Token (Value V) W O

def inputToken : Input Key Token → Token
  | .token _ token | .eof token => token

def Tables.inputCode (tables : Tables) : Input Key Token → Option Nat
  | .token (.terminal (.token key)) _ => tables.runtime.codes[Key.terminal (.token key)]?
  | .eof _ => some 0
  | _ => none

/-- The interpretation of Parse*, active union members, and the SQLite-side
effects and resources is supplied by the client of the binary contract. -/
structure Semantics (V W O D : Type) where
  actions : Actions V W O
  actionBytes : Key → V → List (Option UInt8)
  ownsValues : List (Silmaril.Formats.Lemon.Runtime.Entry PushControl Key (Value V)) → W → Prop
  contextReady : Word → W → Prop
  inputRights : Input Key Token → W → XState → Prop
  worldAt : World V D W → XState → Prop
  worldWrites : Request D → World V D W → Nat → Prop
  effectsAt : Request D → XState → XState → List (Event Key RuleId O) → Prop
  outer : Compilation.Outer D W
  stackDomain : Word → D
  stackLimit : Word → W → BitVec 32
  stackResize : Word → D → Option Compilation.Span → Nat → W → Option Word → W → Prop
  stackRelease : Word → D → Compilation.Span → W → W → Prop

variable {V W O D : Type}

def Semantics.spec (sem : Semantics V W O D) (tables : Tables) (artifact : Artifact) :
    Spec Word Unit PushControl Key RuleId Token (Value V) W O D where
  layout := layout
  entries := artifact.entries
  machine := (tables.runtime.forPush tables.automaton.grammar).machine Value.token
  handler := sem.actions
  rep := {
    encoding := {
      pointer := fun ptr => bytesOfNat ptr 0 8
      context := fun ptr => bytesOfNat ptr.toNat 0 8
      extra := fun _ => bytesOfNat 0 0 8
      control := fun control => (tables.control control).toList.flatMap fun c => bytesOfNat c 0 2
      major := fun key => (tables.runtime.codes[key]?).toList.flatMap fun c => bytesOfNat c 0 2
      minor := fun key value => match value with
        | .token tok => (bytesOfNat tok.text.toNat 0 8 ++ bytesOfNat tok.length.toNat 0 4).map some ++
            List.replicate 4 none
        | .action value => sem.actionBytes key value
      sentinelMajor := [0, 0]
      ownsValues := sem.ownsValues }
    context := id
    extra := fun _ => 0
    major := fun input => BitVec.ofNat 32 ((tables.inputCode input).getD 0)
    token := fun token => [.word token.text, .int token.length]
    inputAt := fun input w s =>
      (∃ code, tables.inputCode input = some code ∧ code < tables.fallback.size ∧
        (match input with | .token .. => 0 < code | .eof _ => code = 0)) ∧
      (inputToken input).readable s ∧ sem.inputRights input w s
    contextReady := fun ptr world => 0 < ptr.toNat ∧ ptr.toNat < Native.userLimit ∧
      0 ≤ (sem.stackLimit ptr world).toInt ∧ (sem.stackLimit ptr world).toInt ≤ 2500 ∧
      sem.contextReady ptr world
    worldAt := sem.worldAt
    worldWrites := sem.worldWrites }
  outer := sem.outer
  growth := some ⟨artifact.stack, sem.stackDomain, 2500, sem.stackLimit, sem.stackResize, sem.stackRelease⟩
  fallback := tables.query
  effectsAt := sem.effectsAt

/-- Desired correctness for the growable standalone engine at the public SQLite
pin. This proposition can be stated before discharging a single machine call. -/
def ValidStandaloneCompilation (parseY : String) (tables : Tables) (artifact : Artifact)
    (sem : Semantics V W O D) : Prop :=
  tables.FromSource parseY ∧ tables.PackedAgrees ∧ artifact.Bound tables ∧
    Compilation.ValidCompilation (sem.spec tables artifact) artifact.image

end Silmaril.Machine.SQLite.Parser.Lemon
