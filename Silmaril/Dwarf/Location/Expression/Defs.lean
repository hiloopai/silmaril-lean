module

/-!
# DWARF integer expressions

Straight-line, explicitly typed expression IR for flat little-endian targets.
See `docs/ssa/dwarf/location.md` for the supported operations and assumptions.
-/

@[expose] public section

namespace Silmaril.Dwarf.Location

inductive Size where
  | byte | half | word | double
  deriving Repr, DecidableEq

def Size.bytes : Size → Nat
  | .byte => 1
  | .half => 2
  | .word => 4
  | .double => 8

def Size.bits (s : Size) : Nat := 8 * s.bytes

def Size.modulus (s : Size) : Nat := 2 ^ s.bits

/-- Reduction modulo the width of the target integer, including negative offsets. -/
def Size.wrap (s : Size) (x : Int) : Nat := (x % s.modulus).toNat

/-- A resolved CU-relative integer base type. Distinct DIEs remain distinct. -/
structure IntegerType where
  die : Nat
  size : Size
  signed : Bool
  deriving Repr, DecidableEq

inductive Ty where
  | generic
  | integer (base : IntegerType)
  deriving Repr, DecidableEq

def Ty.size (addressSize : Size) : Ty → Size
  | .generic => addressSize
  | .integer base => base.size

/-- The generic type is unsigned in integer conversions. -/
def Ty.number (ty : Ty) (bits : Nat) : Int :=
  match ty with
  | .integer b =>
    if b.signed && 2 * bits ≥ b.size.modulus then Int.ofNat bits - b.size.modulus
    else Int.ofNat bits
  | .generic => Int.ofNat bits

/-- Inputs from the machine and unwinder, independent of the location description.
The register callbacks supply at least one address-sized word, low bits first. -/
structure Machine where
  size : Size
  pc : Nat
  reg : Nat → Option Nat
  mem : Nat → Option UInt8
  cfa : Option Nat := none
  entryReg : Nat → Option Nat := fun _ => none

inductive Fault where
  | missingRegister (n : Nat)
  | missingEntryRegister (n : Nat)
  | missingByte (addr : Nat)
  | missingCFA
  | missingFrame
  | addressOverflow
  | invalidWidth
  | invalidFrame
  deriving Repr, DecidableEq

def require {α : Type} (fault : Fault) : Option α → Except Fault α
  | none => .error fault
  | some x => .ok x

def Machine.address (m : Machine) (a : Nat) : Except Fault Nat :=
  if a < m.size.modulus then .ok a else .error .addressOverflow

def Machine.register (m : Machine) (r : Nat) : Except Fault Nat := do
  return (← require (.missingRegister r) (m.reg r)) % m.size.modulus

/-- Every byte is independently observed. Reads may not cross the address-space boundary. -/
def Machine.load (m : Machine) (a : Nat) : Nat → Except Fault Nat
  | 0 => .ok 0
  | n + 1 => do
    let addr ← m.address a
    let b ← require (.missingByte addr) (m.mem addr)
    return b.toNat + 256 * (← m.load (a + 1) n)

inductive Binary where
  | plus | minus | mul | and | or | xor | shl | shr
  | eq | ne | ge | gt | le | lt
  deriving Repr, DecidableEq

/-- Relational comparisons on the generic stack use signed operands. -/
def Size.asSigned (size : Size) (n : Nat) : Int :=
  if 2 * n ≥ size.modulus then Int.ofNat n - size.modulus else Int.ofNat n

def Binary.apply (op : Binary) (size : Size) (x y : Nat) : Except Fault Nat := do
  if (op == .shl || op == .shr) && y ≥ size.bits then throw .invalidWidth
  let n := match op with
    | .plus => x + y
    | .minus => size.wrap (Int.ofNat x - y)
    | .mul => x * y
    | .and => x &&& y
    | .or => x ||| y
    | .xor => x ^^^ y
    | .shl => x <<< y
    | .shr => x >>> y
    | .eq => if x = y then 1 else 0
    | .ne => if x ≠ y then 1 else 0
    | .ge => if size.asSigned x ≥ size.asSigned y then 1 else 0
    | .gt => if size.asSigned x > size.asSigned y then 1 else 0
    | .le => if size.asSigned x ≤ size.asSigned y then 1 else 0
    | .lt => if size.asSigned x < size.asSigned y then 1 else 0
  return n % size.modulus

/-- Arithmetic in this profile accepts the generic type only. Typed integer leaves
can be converted or reinterpreted explicitly. A register location is not a term. -/
inductive Expr : Ty → Type where
  | literal (n : Int) : Expr .generic
  | address (n : Nat) : Expr .generic
  | based (reg : Nat) (delta : Int) : Expr .generic
  | frame (delta : Int) : Expr .generic
  | cfa : Expr .generic
  | entry (reg : Nat) : Expr .generic
  | binary (op : Binary) (lhs rhs : Expr .generic) : Expr .generic
  | load (bytes : Nat) (addr : Expr .generic) : Expr .generic
  | constant (base : IntegerType) (bits : Nat) : Expr (.integer base)
  | register (base : IntegerType) (reg : Nat) : Expr (.integer base)
  | typedLoad (base : IntegerType) (addr : Expr .generic) : Expr (.integer base)
  | convert {src : Ty} (dst : Ty) (arg : Expr src) : Expr dst
  | reinterpret {src : Ty} (dst : Ty) (arg : Expr src) : Expr dst

/-- Evaluate to an unsigned bit pattern. `fb` is absent while computing the frame base. -/
def Expr.eval (m : Machine) (fb : Option Nat) : {ty : Ty} → Expr ty → Except Fault Nat
  | _, .literal n => .ok (m.size.wrap n)
  | _, .address a => m.address a
  | _, .based r d => do
    return m.size.wrap (Int.ofNat (← m.register r) + d)
  | _, .frame d => do
    let a ← m.address (← require .missingFrame fb)
    return m.size.wrap (Int.ofNat a + d)
  | _, .cfa => do m.address (← require .missingCFA m.cfa)
  | _, .entry r => do
    return (← require (.missingEntryRegister r) (m.entryReg r)) % m.size.modulus
  | _, .binary op l r => do op.apply m.size (← l.eval m fb) (← r.eval m fb)
  | _, .load n a => do
    if n == 0 || n > m.size.bytes then throw .invalidWidth
    m.load (← a.eval m fb) n
  | _, .constant b n =>
    if n < b.size.modulus then .ok n else .error .invalidWidth
  | _, .register b r => do
    if b.size.bytes > m.size.bytes then throw .invalidWidth
    return (← m.register r) % b.size.modulus
  | _, .typedLoad b a => do m.load (← a.eval m fb) b.size.bytes
  | _, .convert (src := src) dst arg => do
    return (dst.size m.size).wrap (src.number (← arg.eval m fb))
  | _, .reinterpret (src := src) dst arg =>
    if src.size m.size == dst.size m.size then arg.eval m fb else .error .invalidWidth

end Silmaril.Dwarf.Location
