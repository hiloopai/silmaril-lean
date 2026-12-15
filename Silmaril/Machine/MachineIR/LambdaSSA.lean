module

public import Silmaril.Machine.MachineIR.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Defs

/-! A typed lambda-SSA export. Tests branch on the *current* instruction
pointer. Every case introduces a fresh de Bruijn binder. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR
open Silmaril.X86 (Word Byte)
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm)

abbrev Table := List (Word × Row)

def lookup : Table → Code
  | [] => fun _ => none
  | (pc, row) :: rest => fun k => if k = pc then some row else lookup rest k

/-- A sparse table may have holes but no overlapping or wrapping slices.
Every row must independently validate. -/
def wellFormed : Table → Bool
  | [] => true
  | (pc, row) :: rest =>
    let limit := pc.toNat + row.bytes.length
    validate row.bytes row.op && limit ≤ 2^64 &&
      rest.all (fun (q, r) => limit ≤ q.toNat || q.toNat + r.bytes.length ≤ pc.toNat) &&
      wellFormed rest

/-- Propose a contiguous table from explicit instruction boundaries. -/
def assemble : Word → List (List Byte) → Option Table
  | _, [] => some []
  | pc, bytes :: rest => do
    let op ← compile bytes
    let limit := pc.toNat + bytes.length
    guard (limit < 2^64 || (limit == 2^64 && rest.isEmpty))
    let rows ← assemble (BitVec.ofNat 64 limit) rest
    return (pc, ⟨bytes, op⟩) :: rows

/-- Stronger criterion for independent replay on the open x86 machine.
This check does not use the combined profile's decoder. -/
def legacyRow (r : Row) : Bool :=
  let n := r.bytes.length
  (Silmaril.X86.Str9FsXN.decode r.bytes).any (fun (i, k) =>
    k == n && decide (lower (.int i) n = r.op)) ||
  (Silmaril.X86.Str9FsX.decodeSseL r.bytes).any (fun (i, k) =>
    k == n && decide (lower (.simd i) n = r.op))

def legacyTable (t : Table) : Bool := t.all fun r => legacyRow r.2

namespace SSA

inductive Base where
  | state | failure
  deriving DecidableEq, Repr

abbrev inputTy : Silmaril.Ty Base := .base .state
abbrev outputTy : Silmaril.Ty Base := .coprod inputTy (.base .failure)

inductive Atom where
  | test (pc : Word)
  | execute (row : Row)
  | miss
  deriving DecidableEq, Repr

instance : Silmaril.HasTy Atom (Silmaril.Ty Base) where
  src _ := inputTy
  trg
    | .test _ => .coprod inputTy inputTy
    | .execute _ | .miss => outputTy

inductive Datum where
  | state (s : State)
  | refusal (r : Refusal)
  | stopped (f : Stop)

def result : Except Refusal Result → Value Datum
  | .ok (.ok s) => .inl (.atom (.state s))
  | .ok (.error f) => .inr (.atom (.stopped f))
  | .error r => .inr (.atom (.refusal r))

def applyAtom (op : Atom) (s : State) : Value Datum :=
  match op with
  | .test pc =>
    if s.cpu.core.rip = pc then .inl (.atom (.state s)) else .inr (.atom (.state s))
  | .execute row => result (checkedStep (fun _ => some row) s)
  | .miss => result (.error .noEntry)

/-- All mutable machine state travels in the SSA argument. -/
def instr (op : Atom) (a : Value Datum) (_ : Unit) (b : Value Datum) (_ : Unit) : Prop :=
  ∃ s, a = .atom (.state s) ∧ b = applyAtom op s

def dispatch : Table → Tm Atom
  | [] => .op .miss (.var 0)
  | (pc, row) :: rest => .case (.op (.test pc) (.var 0)) (.op (.execute row) (.var 0)) (dispatch rest)

/-- Unroll `k` steps, propagating the first stop or refusal. Jump, call,
return, loop and REP transitions all re-enter through the updated RIP. -/
def program (table : Table) : Nat → Tm Atom
  | 0 => .inl (.var 0)
  | k + 1 => .case (dispatch table) (program table k) (.inr (.var 0))

end SSA
end Silmaril.Machine.MachineIR
