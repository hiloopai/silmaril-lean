module

public import Silmaril.SSA.SQLite.LLVMLifting.Text.Defs

/-! # Spelling and static semantics of two nullable LLVM getter forms

Operand types, dominance, CFG edges, phi predecessors and the only possible
store are fixed by the constructors. Local names are shared by blocks and
values. See `docs/ssa/llvm-text.md` for the projection and LLVM references.
-/

@[expose] public section

namespace Silmaril.SSA.LLVMText

open SQLite.LLVMLifting (Alignment)

/-- Exposed decimal spelling for reduction in a downstream module.
The pinned toolchain hides the body of `Nat.toDigits`. -/
def decimal (n : Nat) : String := String.ofList (digits (n + 1) n [])
where
  digits : Nat → Nat → List Char → List Char
    | 0, _, ds => ds
    | fuel + 1, k, ds =>
      let ds := Char.ofNat (48 + k % 10) :: ds
      if k < 10 then ds else digits fuel (k / 10) ds

/-- AS0 uses 64-bit pointers and indices. Only this little-endian layout is admitted. -/
def dataLayout :=
  "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

def triple := "x86_64-pc-linux-gnu"

def quoted (s : String) := "\"" ++ s ++ "\""

def targetTokens : List String :=
  ["target", "datalayout", "=", quoted dataLayout, "target", "triple", "=", quoted triple]

/-- Two inbounds GEPs. The named, unpacked pair is exactly `{ i32, i32 }`. -/
inductive GEP where
  | byte (index : Nat)
  | second (pair : String)
  deriving DecidableEq

def GEP.offset : GEP → Nat
  | .byte n => n
  | .second _ => 4

/-- The sole local allocation is a fresh, nonescaping, align-8 pointer slot. -/
structure Spill where
  slot : String
  compared : String
  base : String
  deriving DecidableEq

/-- Bare names omit the sigils. Absent argument and entry names consume slots.
The optional attribute group has one of two closed definitions (see `groupTokens`). -/
structure Getter where
  symbol : String
  dsoLocal : Bool
  noundef : Bool
  readonly : Bool
  localUnnamedAddr : Bool
  group : Option Nat
  argument : Option String
  entry : Option String
  spill : Option Spill
  test : String
  testEq : Bool
  readBlock : String
  address : String
  gep : GEP
  loaded : String
  align : Alignment
  zeroBlock : Option String
  joinBlock : String
  result : String
  readFirst : Bool
  deriving DecidableEq

def Getter.ptr (g : Getter) := g.argument.getD "0"

def Getter.start (g : Getter) := g.entry.getD (if g.ptr = "0" then "1" else "0")

/-- Definitions in textual order, including the implicit entry label. -/
def Getter.locals (g : Getter) : List String :=
  [g.ptr, g.start] ++ (g.spill.toList.flatMap fun s => [s.slot, s.compared]) ++
  [g.test, g.readBlock] ++ (g.spill.toList.map Spill.base) ++ [g.address, g.loaded] ++
  g.zeroBlock.toList ++ [g.joinBlock, g.result]

def initial (c : Char) := c.isAlpha || c == '_' || c == '.' || c == '$'

def named (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => initial c && cs.all (fun d => initial d || d.isDigit || d == '-')

/-- Named definitions leave the shared unnamed-slot counter unchanged. -/
def numbered : Nat → List String → Bool
  | _, [] => true
  | n, x :: xs =>
    if named x then numbered n xs else x == decimal n && numbered (n + 1) xs

def GEP.valid : GEP → Bool
  | .second pair => named pair
  | .byte n => decide (n < 2^63)

def validSymbol (s : String) := named s && s.toList.take 5 != "llvm.".toList

/-- Static obligations independent of the parser and of invocation safety. -/
def Getter.WellFormed (g : Getter) : Prop :=
  validSymbol g.symbol = true ∧
  g.group.getD 0 < 2^31 ∧ g.gep.valid = true ∧
  g.locals.Nodup ∧ numbered 0 g.locals = true
  deriving Decidable

def ref (s : String) := "%" ++ s

def pairTokens (s : String) := [ref s, "=", "type", "{", "i32", ",", "i32", "}"]

/-- Preserve the entire referenced Clang 19 group, including its memory effects.
No unknown key or extra attribute can be absorbed by a wildcard. -/
def groupTokens (spilled : Bool) (n : Nat) : List String :=
  ["attributes", "#" ++ decimal n, "=", "{"] ++
  (if spilled then
    ["noinline", "nounwind", "optnone", "uwtable", quoted "frame-pointer", "=", quoted "all"]
  else
    ["mustprogress", "nofree", "norecurse", "nosync", "nounwind", "willreturn",
     "memory", "(", "argmem:", "read", ")", "uwtable"]) ++
  [quoted "min-legal-vector-width", "=", quoted "0",
   quoted "no-trapping-math", "=", quoted "true",
   quoted "stack-protector-buffer-size", "=", quoted "8",
   quoted "target-cpu", "=", quoted "x86-64",
   quoted "target-features", "=", quoted "+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87",
   quoted "tune-cpu", "=", quoted "generic", "}"]

def flag (b : Bool) (s : String) := if b then [s] else []

def Getter.header (g : Getter) :=
  ["define"] ++ flag g.dsoLocal "dso_local" ++ ["i32", "@" ++ g.symbol, "(", "ptr"] ++
  flag g.noundef "noundef" ++ flag g.readonly "readonly" ++ g.argument.toList.map ref ++
  [")"] ++ flag g.localUnnamedAddr "local_unnamed_addr" ++
  (g.group.toList.map fun n => "#" ++ decimal n) ++ ["{"] ++
  (g.entry.toList.map fun b => b ++ ":")

def reload (dest slot : String) :=
  [ref dest, "=", "load", "ptr", ",", "ptr", ref slot, ",", "align", "8"]

def Getter.branch (g : Getter) :=
  let spill := g.spill.toList.flatMap fun s =>
    [ref s.slot, "=", "alloca", "ptr", ",", "align", "8",
     "store", "ptr", ref g.ptr, ",", "ptr", ref s.slot, ",", "align", "8"] ++
    reload s.compared s.slot
  let p := (g.spill.map Spill.compared).getD g.ptr
  let zero := g.zeroBlock.getD g.joinBlock
  let (yes, no) := if g.testEq then (zero, g.readBlock) else (g.readBlock, zero)
  spill ++ [ref g.test, "=", "icmp", if g.testEq then "eq" else "ne", "ptr", ref p, ",", "null",
    "br", "i1", ref g.test, ",", "label", ref yes, ",", "label", ref no]

def Getter.read (g : Getter) :=
  let base := ref ((g.spill.map Spill.base).getD g.ptr)
  let indices := match g.gep with
    | .byte n => ["i8", ",", "ptr", base, ",", "i64", decimal n]
    | .second pair => [ref pair, ",", "ptr", base, ",", "i32", "0", ",", "i32", "1"]
  [g.readBlock ++ ":"] ++ (g.spill.toList.flatMap fun s => reload s.base s.slot) ++
  [ref g.address, "=", "getelementptr", "inbounds"] ++ indices ++
  [ref g.loaded, "=", "load", "i32", ",", "ptr", ref g.address, ",", "align",
   decimal g.align.bytes, "br", "label", ref g.joinBlock]

def Getter.join (g : Getter) :=
  let read := ["[", ref g.loaded, ",", ref g.readBlock, "]"]
  let zero := ["[", "0", ",", ref (g.zeroBlock.getD g.start), "]"]
  (g.zeroBlock.toList.flatMap fun b => [b ++ ":", "br", "label", ref g.joinBlock]) ++
  [g.joinBlock ++ ":", ref g.result, "=", "phi", "i32"] ++
  (if g.readFirst then read ++ [","] ++ zero else zero ++ [","] ++ read) ++
  ["ret", "i32", ref g.result, "}"]

/-- Independent positive grammar. Uses and edge destinations come from their
binders, never from an unchecked identifier supplied by the parser. -/
def Getter.tokens (g : Getter) : List String :=
  let decl := match g.gep with
    | .byte _ => []
    | .second pair => pairTokens pair
  targetTokens ++ decl ++ g.header ++ g.branch ++ g.read ++ g.join ++
    g.group.toList.flatMap (groupTokens g.spill.isSome)

end Silmaril.SSA.LLVMText
