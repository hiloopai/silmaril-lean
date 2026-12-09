module

/-! Data format for the independent oracle specialization. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle

inductive Field where
  | lit (n : Nat)
  | field (divisor modulus offset : Nat)

def Field.eval (lane : Nat) : Field → Nat
  | .lit n => n
  | .field d m k => lane / d % m + k

inductive Direction where
  | read | write
  deriving DecidableEq, Repr

structure Access (V : Type) where
  kind : Direction
  addr : Nat
  value : V
  deriving DecidableEq, Repr

def Access.eval (lane : Nat) (a : Access Field) : Access Nat :=
  ⟨a.kind, a.addr, a.value.eval lane⟩

structure Row where
  pc : Nat
  fetch : List Nat
  window : List Nat
  next : Nat
  sp : Nat
  ret : Bool
  ops : List (Access Field)

structure Path where
  rows : List Row
  count : Nat

/-- The independent literal window includes lookahead, skipped displacements
and padding. Only `fetch` represents actual instruction reads. -/
def rowBytes (code : List Nat) (r : Row) : Bool :=
  !r.fetch.isEmpty && r.fetch.length ≤ 15 &&
  (code.drop r.pc).take 15 == r.window && (code.drop r.pc).take r.fetch.length == r.fetch

/-- Fetch can be shorter than the instruction span on an untaken branch.
Only a terminal C3 with the popped RIP and advanced RSP completes. -/
def checks (code : List Nat) (pc : Nat) : List Row → Bool
  | [] => false
  | r :: rest =>
    r.pc == pc && rowBytes code r &&
    if r.ret then rest.isEmpty && r.fetch == [195] && r.next == 4096 && r.sp == 80
    else r.sp == 72 && checks code r.next rest

/-- Each nonempty group retains the byte callbacks of one instruction in order. -/
def groups (rows : List Row) (lane : Nat) : List (List (Access Nat)) :=
  (rows.filter fun r => !r.ops.isEmpty).map fun r => r.ops.map (Access.eval lane)

/-- Full columns of 128 consecutive lanes per block. Only used in replay. -/
def tabulate (p : Path) (first blocks : Nat) :=
  (p.count, p.rows.map fun r =>
    (r.pc, r.fetch, r.window, r.next, r.sp, r.ret, r.ops.map fun a =>
      let column := (List.range blocks).map fun j =>
        (List.range 128).map fun i => a.value.eval (first + 128*j + i)
      Access.mk a.kind a.addr column))

end Silmaril.Machine.Ghidra.Varint.CodecOracle
