module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.PCode

/-! Exact syntactic recognition. Runtime guards remain in step. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
open Vex

def operand? : Raw.Expr → Option Operand
  | .const 64 v => some (.literal v)
  | .get r 64 => some (.slot (.reg r))
  | .tmp i => some (.slot (.unique i))
  | _ => none

def write? (dst : Slot) : Raw.Expr → Option Op
  | .op name [a,b] => do
    let x ← operand? a
    let y ← operand? b
    if name = "Iop_CmpEQ64" then return .INT_EQUAL dst x y
    if name = "Iop_Add64" then return .INT_ADD dst x y
    if name = "Iop_Sub64" then return .INT_SUB dst x y
    none
  | .load .le 64 a => do
    let .unique i := dst | none
    return .LOAD i (← operand? a)
  | e => (operand? e).map (.COPY dst)

def op? : Raw.Stmt → Option Op
  | .exit (.tmp i) pc kind ip =>
    if kind = "Ijk_Boring" ∧ ip = offRIP then some (.CBRANCH pc i) else none
  | .mark p n d => some (.IMARK p n d)
  | .abiHint a n b => do return .abiHint (← operand? a) n (← operand? b)
  | .put r e => write? (.reg r) e
  | .wrTmp i e => write? (.unique i) e
  | .store .le a v => do return .STORE (← operand? a) (← operand? v)
  | _ => none

def next? (kind : String) (resume : Option Nat) (a : Operand) : Option Next :=
  if kind = "Ijk_Boring" ∧ resume = none then some (.boring a)
  else if kind = "Ijk_Call" then resume.map (.call a)
  else if kind = "Ijk_Ret" ∧ resume = none then
    match a with
    | .slot s => some (.ret s)
    | _ => none
  else none

def normalize (b : Block) : Option (Code Next) := do
  unless b.raw.ipOffset = offRIP do none
  let ops ← b.raw.statements.mapM op?
  let a ← operand? b.raw.next
  let last ← next? b.raw.jumpKind b.continuation a
  return ⟨b.raw.address, b.raw.types, ops, last⟩

def decodeRaw (b : Block) : Option (Code Terminal) := (normalize b).map decode

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
