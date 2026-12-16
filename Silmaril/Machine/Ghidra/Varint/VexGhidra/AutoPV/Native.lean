module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec

namespace Native
abbrev E := Vex.Raw.Expr
abbrev B := Vex.Raw.Block
abbrev Cells := List (Nat × Nat × E)

def offset : Varnode → Option Nat
  | .RAX | .EAX | .AL => some 16
  | .RCX | .ECX | .CL => some 24
  | .RDX | .EDX | .DL => some 32
  | .RSP => some 48
  | .RSI | .ESI | .SIL => some 64
  | .RDI => some 72
  | .R8 | .R8D | .R8B => some 80
  | .R9 | .R9D => some 88
  | _ => none

def flag : Varnode → Option Nat
  | .CF => some 0
  | .OF => some 8
  | .SF => some 16
  | .ZF => some 24
  | .PF => some 32
  | _ => none

def op (name : String) (xs : List E) : E := .op ("Iop_" ++ name) xs

def cast (a d : Nat) (x : E) (signed := false) : E :=
  if a == d then x else
    op (toString a ++ (if a > d then "to" else if signed then "Sto" else "Uto") ++ toString d) [x]

def read (cells : Cells) (v : Varnode) : Option E := do
  match v with
  | .k n x =>
    guard (n ∈ [1,4,8] && x < modulus n)
    return .const (8*n) x
  | .u i n =>
    let (_, w, x) ← cells.find? (·.1 == i)
    guard (w == n)
    return x
  | _ =>
    if let some shift := flag v then
      return cast 64 8 (op "Shr64" [.get 152 64, .const 8 shift])
    return cast 64 (8*v.size) (.get (← offset v) 64)

def nz (x : E) : E := op "CmpNE8" [x, .const 8 0]

def unary (u : Unary) (d w : Nat) (x : E) : E :=
  match u with
  | .COPY => x
  | .INT_ZEXT => cast w d x
  | .INT_SEXT => cast w d x true
  | .BOOL_NEGATE => cast 1 8 (op "CmpEQ8" [x, .const 8 0])
  | .POPCOUNT =>
    (List.range w).foldl (fun acc i =>
      let bit := op "Shr64" [cast w 64 x, .const 8 i]
      op "Add8" [acc, op "And8" [cast 64 8 bit, .const 8 1]]) (.const 8 0)

def binary (b : Binary) (w v : Nat) (x y : E) : E :=
  let ar := fun name a c => op (name ++ toString w) [a, c]
  let lt := fun a c => op "CmpLT64U" [cast w 64 a, cast w 64 c]
  let byte := fun a => cast 1 8 a
  match b with
  | .INT_ADD => ar "Add" x y
  | .INT_SUB => ar "Sub" x y
  | .INT_MULT => ar "Mul" x y
  | .INT_AND => ar "And" x y
  | .INT_OR => ar "Or" x y
  | .INT_XOR => ar "Xor" x y
  | .INT_EQUAL => byte (ar "CmpEQ" x y)
  | .INT_NOTEQUAL => byte (ar "CmpNE" x y)
  | .BOOL_OR => byte (nz (ar "Or" x y))
  | .INT_LESS => byte (lt x y)
  | .INT_SLESS => byte (op "CmpLT64S" [cast w 64 x true, cast w 64 y true])
  | .INT_CARRY => byte (lt (ar "Add" x y) x)
  | .INT_SCARRY | .INT_SBORROW =>
    let add := b == .INT_SCARRY
    let z := ar (if add then "Add" else "Sub") x y
    let bits := ar "And" (ar "Xor" x z) (ar "Xor" y (if add then z else x))
    cast w 8 (ar "Shr" bits (.const 8 (w-1)))
  | .INT_RIGHT | .INT_LEFT =>
    let count := op "And8" [cast v 8 y, .const 8 (w-1)]
    .ite (op "CmpLT64U" [cast v 64 y, .const 64 w])
      (ar (if b == .INT_RIGHT then "Shr" else "Shl") x count) (.const w 0)

def append (b : B) (s : Vex.Raw.Stmt) : B := { b with statements := b.statements ++ [s] }

def bindTemp (b : B) (n : Nat) (x : E) : B :=
  append { b with types := b.types ++ [8*n] } (.wrTmp b.types.length x)

def merge (off w shift : Nat) (x : E) : E :=
  let mask := 2^64 - 1 - (2^w - 1)*2^shift
  op "Or64" [op "And64" [.get off 64, .const 64 mask],
    op "Shl64" [cast w 64 x, .const 8 shift]]

def emit : Body → B → Cells → Option B
  | .check ok k, b, c => if ok then emit k b c else none
  | .wrTmp n expr k, b, c => do
    guard (n ∈ [1,4,8])
    let x ← match expr with
      | .un u d a (.get v) => do pure (unary u (8*d) (8*a) (← read c v))
      | .bin p a (.get v) (.get z) => do
        pure (binary p (8*a) (8*z.size) (← read c v) (← read c z))
      | _ => none
    emit k (bindTemp b n x) c
  | .load8 (.get a) k, b, c => do
    emit k (bindTemp b 1 (.load .le 8 (← read c a))) c
  | .put d (.tmp 0) k, b, c => do
    let x := Vex.Raw.Expr.tmp (b.types.length - 1)
    if let .u i n := d then
      guard (i % 8 == 0)
      emit k b ((i,n,x)::c)
    else if let some shift := flag d then
      emit k (append b (.put 152 (merge 152 8 shift x))) c
    else
      let off ← offset d
      guard (d.size != 1 && off != 48)
      emit k (append b (.put off (if d.size == 4 then merge off 32 0 x else x))) c
  | .storeLE (.get a) _ (.get x) k, b, c => do
    emit k (append b (.store .le (← read c a) (← read c x))) c
  | .exit (.get x) t k, b, c => do
    guard (t < 2^64)
    emit k (append b (.exit (nz (← read c x)) t "Ijk_Boring" 184)) c
  | .jump t, b, _ => if t < 2^64 then some { b with next := .const 64 t } else none
  | .fall, b, _ => some b
  | .ret, b, _ => some { b with
      types := [64,64,64,64], jumpKind := "Ijk_Ret", next := .tmp 1,
      statements := b.statements ++ [
        .wrTmp 0 (.get 48 64), .wrTmp 1 (.load .le 64 (.tmp 0)),
        .wrTmp 2 (op "Add64" [.tmp 0, .const 64 8]), .put 48 (.tmp 2),
        .wrTmp 3 (op "Sub64" [.tmp 2, .const 64 128]), .abiHint (.tmp 3) 128 (.tmp 1)] }
  | _, _, _ => none

def translate (i : Instr) : Option B := do
  guard (0 < i.size && i.size ≤ 15 && i.pc + i.size < 2^64)
  emit (compile i).body
    { address := i.pc, types := [], statements := [.mark i.pc i.size 0],
      next := .const 64 (i.pc+i.size) } []

def pack (r : Regs) : Vex.Guest :=
  { rax := r.rax, rcx := r.rcx, rdx := r.rdx, rsp := r.rsp, rsi := r.rsi,
    rdi := r.rdi, r8 := r.r8, r9 := r.r9,
    ccDep1 := r.cf + 256*(r.of_ + 256*(r.sf + 256*(r.zf + 256*r.pf))) }

def project (g : Vex.Guest) : Regs :=
  let byte := fun i => g.ccDep1 / 256^i % 256
  { rax := g.rax, rcx := g.rcx, rdx := g.rdx, rsp := g.rsp, rsi := g.rsi,
    rdi := g.rdi, r8 := g.r8, r9 := g.r9,
    cf := byte 0, of_ := byte 1, sf := byte 2, zf := byte 3, pf := byte 4 }

def bounded (r : Regs) : Bool :=
  [r.rax,r.rcx,r.rdx,r.rsp,r.rsi,r.rdi,r.r8,r.r9].all (· < 2^64) &&
  [r.cf,r.of_,r.sf,r.zf,r.pf].all (· < 256)

/-- None indicates export failure or an unexpected VEX fault. -/
def invoke (code : List Instr) (l : Layout) (fuel pc : Nat) (r : Regs) (m : State) :
    Option (Except Fault (Regs × State)) := do
  guard (bounded r)
  let blocks ← code.mapM translate
  match Vex.execute .withMemory blocks l fuel pc (pack r) m with
  | .ok (g, s) => some (.ok (project g, s))
  | .error (.mem f) => some (.error f)
  -- I32 is valid for constants and temps, and emitted loads are I8. Only
  -- a four-byte store raises this width fault before Codec.store is called.
  | .error (.badWidth 32) => some (.error .badWidth)
  | .error (.badPC _) => some (.error .badPC)
  | .error .exhausted => some (.error .exhausted)
  | _ => none
