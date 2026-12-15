module

public import Silmaril.Machine.MachineIR.LambdaSSA

/-! Proof-checked replacement of integer summaries and composition of
partial instruction interpreters. The reference byte validator remains
independent of these rewrites. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Rewrite
open Silmaril.X86.Bir9 (E Block)

/-- The low-width self-XOR result is zero, also through a zero extension.
Only the GPR expression changes. In particular, XOR's flags are retained. -/
def clear : E → E
  | .alu w .xor a b => if a = b then .imm 0 else .alu w .xor a b
  | .zext k (.alu w .xor a b) => if a = b then .imm 0 else .zext k (.alu w .xor a b)
  | e => e

def clearRegs (b : Block) : Block :=
  { b with regs := b.regs.map fun (r, e) => (r, clear e) }

/-- Use the existing proved BIR simplifier for widths, addresses and
constants before folding zero idioms. No memory effects are discarded. -/
def normalize : Op → Op
  | .bir b => .bir (clearRegs b.simp)
  | .prim i n => .prim i n

def inScope : Op → Bool
  | .bir b => Scope.block b
  | .prim _ n => 0 < n && n ≤ Silmaril.X86.maxInstrLength

/-- A proposal can differ from the canonical summary if the two have the
same normal form and the proposal is independently well scoped. -/
def check (original proposed : Op) : Bool :=
  inScope proposed && decide (normalize original = normalize proposed)

/-- A backend is partial *at translation time*. An accepted interpretation
must preserve all modeled faults. An unhandled form goes to the next backend. -/
abbrev Backend := Op → Option (State → Result)

def select (backends : List Backend) (op : Op) : State → Result :=
  match backends with
  | [] => op.eval
  | backend :: rest =>
    match backend op with
    | some f => f
    | none => select rest op

def propose (candidates : Op → Option Op) : Backend := fun original => do
  let target ← candidates original
  guard (check original target)
  return target.eval

/-- Bytes and scope are validated *before* calling any backend. -/
def step (backends : List Backend) (table : Table) := checkedWith (select backends) (lookup table)

end Silmaril.Machine.MachineIR.Rewrite
