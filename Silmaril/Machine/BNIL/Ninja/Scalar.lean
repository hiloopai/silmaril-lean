module

public import Silmaril.Machine.BNIL.Defs

@[expose] public section

namespace Silmaril.Machine.BNIL.Ninja

abbrev Vars := Array (Option UInt64)

/-- The source never observes the importer's temporary slots. -/
def Agree (scratch : Nat → Bool) (v w : Vars) : Prop :=
  ∀ i, scratch i = false → v[i]? = w[i]?

/-- Decoded scalar operands. Widths are in bits except on a memory read,
    which carries a byte count. The destination on a fetch is an annotation
    supplied by the importer. It has no effect on source evaluation. -/
inductive Scalar where
  | literal (bits : Nat) (word : UInt64)
  | read (bits slot : Nat)
  | binary (op : Binary) (lhs rhs : Scalar)
  | cast (kind : Cast) (bits : Nat) (arg : Scalar)
  | fetch (dst bytes : Nat) (addr : Scalar)
  deriving Inhabited, Repr

namespace Scalar

def width : Scalar → Nat
  | .literal bits _ | .read bits _ | .cast _ bits _ => bits
  | .binary op lhs _ => if op.comparison then 1 else lhs.width
  | .fetch _ bytes _ => 8 * bytes

/-- Left-to-right, strict scalar evaluation with loads at their original tree
    positions. Local reads project the low bits of a register or SSA name.
    The memory image is shared with the caller, as is the chronological log. -/
def eval (v : Vars) (l : MemoryLayout) (tag : UInt64) (s : State) :
    Scalar → Except String (UInt64 × State)
  | .literal bits word => pure (mask bits word, s)
  | .read bits slot => do
    let some (some word) := v[slot]? | throw s!"read of undefined local {slot}"
    return (mask bits word, s)
  | .binary op lhs rhs => do
    let (a, mid) ← lhs.eval v l tag s
    let (b, after) ← rhs.eval v l tag mid
    return (evalBinary op lhs.width a b, after)
  | .cast kind bits arg => do
    let (word, after) ← arg.eval v l tag s
    return (mask bits (if kind == .sext then signExtend arg.width word else word), after)
  | .fetch _ bytes addr => do
    let (address, mid) ← addr.eval v l tag s
    checkAccess l address bytes
    let word ← loadBytes mid.memory address bytes .little
    return (mask (8 * bytes) word, {mid with
      trace := mid.trace.push ⟨tag, .load, address, bytes, word⟩})

/-- For positions checked to contain no memory reads. -/
def pureEval (v : Vars) (e : Scalar) : Except String UInt64 :=
  (e.eval v ⟨[]⟩ 0 {}).map Prod.fst

/-- A failure when all local operands exist can only be a memory fault. -/
def defined (v : Vars) : Scalar → Bool
  | .literal .. => true
  | .read _ slot => (v[slot]?.join).isSome
  | .binary _ lhs rhs => lhs.defined v && rhs.defined v
  | .cast _ _ arg | .fetch _ _ arg => arg.defined v

/-- Residual pure expression, with each load replaced by its saved result. -/
def expr : Scalar → Expr
  | .literal bits word => .literal bits word
  | .read bits slot => .var bits slot
  | .binary op lhs rhs => .binary op lhs.expr rhs.expr
  | .cast kind bits arg => .cast kind bits arg.expr
  | .fetch dst bytes _ => .var (8 * bytes) dst

def loads : Scalar → List Stmt
  | .literal .. | .read .. => []
  | .binary _ lhs rhs => lhs.loads ++ rhs.loads
  | .cast _ _ arg => arg.loads
  | .fetch dst bytes addr => addr.loads ++ [.load dst bytes .little addr.expr]

/-- Admit at most one embedded load per scalar. Its temporary must be
    disjoint from *all* source reads, including those preceding the load. -/
def safe (scratch : Nat → Bool) (locals : Nat) : Scalar → Bool
  | .literal .. => true
  | .read _ slot => !scratch slot && slot < locals
  | .binary _ lhs rhs =>
    lhs.safe scratch locals && rhs.safe scratch locals && (lhs.loads.isEmpty || rhs.loads.isEmpty)
  | .cast _ _ arg => arg.safe scratch locals
  | .fetch dst _ addr =>
    addr.safe scratch locals && addr.loads.isEmpty && scratch dst && dst < locals

end Scalar
end Silmaril.Machine.BNIL.Ninja
