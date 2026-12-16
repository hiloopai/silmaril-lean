module

/-!
# Virtual unwind rules (DWARF 4 and 5, §6.4)

A compiler can supply normalized rules directly. Offsets here are signed byte
displacements after factoring. See `docs/ssa/dwarf/frame.md` for the observation model.
-/

@[expose] public section

namespace Silmaril.Dwarf.Frame

/-- Flat targets with one address-sized word per observed column. -/
inductive Width where
  | w32 | w64
  deriving DecidableEq, Repr

def Width.bytes : Width → Nat
  | .w32 => 4
  | .w64 => 8

def Width.limit (w : Width) : Nat := 2 ^ (8 * w.bytes)

inductive CfaRule where
  | undefined
  | base (reg : Nat) (offset : Int)
  | expression (block : List UInt8)
  deriving DecidableEq, Repr

/-- A rule for a previous-frame column. Register operands read the current frame. -/
inductive Rule where
  | undefined | sameValue
  | offset (bytes : Int)
  | valOffset (bytes : Int)
  | register (reg : Nat)
  | expression (block : List UInt8)
  | valExpression (block : List UInt8)
  deriving DecidableEq, Repr

structure Rules where
  cfa : CfaRule := .undefined
  reg : Nat → Rule := fun _ => .undefined

/-- Immutable observations at the instruction being checked. Memory is a partial
word load including the target's byte order. Missing observations stay missing. -/
structure Machine where
  width : Width
  reg : Nat → Option Nat
  load : Nat → Option Nat

inductive Error where
  | undefinedCfa
  | undefinedColumn (reg : Nat)
  | missingRegister (reg : Nat)
  | missingWord (addr : Nat)
  | outOfRange
  | unsupportedExpression
  | expressionFailure (reason : String)
  | cfaMismatch (expected actual : Nat)
  | columnMismatch (reg expected actual : Nat)
  deriving DecidableEq, Repr

/-- A partial scalar expression interpreter. The optional value is the initial
stack element for register expressions. The default rejects every block. -/
abbrev Evaluator := Machine → Option Nat → List UInt8 → Except Error Nat

def rejectExpressions : Evaluator := fun _ _ _ => .error .unsupportedExpression

def Width.word (w : Width) (v : Nat) : Except Error Nat :=
  if v < w.limit then .ok v else .error .outOfRange

def Width.add (w : Width) (base : Nat) (offset : Int) : Except Error Nat :=
  let addr := (base : Int) + offset
  if base < w.limit ∧ 0 ≤ addr then w.word addr.toNat else .error .outOfRange

def Machine.readReg (m : Machine) (reg : Nat) : Except Error Nat :=
  match m.reg reg with
  | none => .error (.missingRegister reg)
  | some v => m.width.word v

def Machine.readWord (m : Machine) (addr : Nat) : Except Error Nat :=
  if addr + m.width.bytes ≤ m.width.limit then
    match m.load addr with
    | none => .error (.missingWord addr)
    | some v => m.width.word v
  else .error .outOfRange

def CfaRule.recover (rule : CfaRule) (m : Machine)
    (eval : Evaluator := rejectExpressions) : Except Error Nat :=
  match rule with
  | .undefined => .error .undefinedCfa
  | .base r d => (m.readReg r).bind fun v => m.width.add v d
  | .expression e => (eval m none e).bind m.width.word

/-- Recover one caller column without writing back to the observed registers. -/
def Rule.recover (rule : Rule) (m : Machine) (cfa reg : Nat)
    (eval : Evaluator := rejectExpressions) : Except Error Nat :=
  match rule with
  | .undefined => .error (.undefinedColumn reg)
  | .sameValue => m.readReg reg
  | .register r => m.readReg r
  | .offset d => (m.width.add cfa d).bind m.readWord
  | .valOffset d => m.width.add cfa d
  | .expression e => (eval m (some cfa) e).bind m.readWord
  | .valExpression e => (eval m (some cfa) e).bind m.width.word

/-- Independent expected CFA, return address and additional caller columns. -/
structure Snapshot where
  cfa : Nat
  returnAddress : Nat
  registers : List (Nat × Nat)

def Snapshot.columns (s : Snapshot) (returnReg : Nat) : List (Nat × Nat) :=
  (returnReg, s.returnAddress) :: s.registers

def checkColumns (rules : Rules) (m : Machine) (cfa : Nat) (eval : Evaluator) :
    List (Nat × Nat) → Except Error Unit
  | [] => .ok ()
  | (r, expected) :: rest =>
    ((rules.reg r).recover m cfa r eval).bind fun actual =>
      if actual = expected then checkColumns rules m cfa eval rest
      else .error (.columnMismatch r expected actual)

/-- Check one virtual unwind, including the return column even for an empty request. -/
def validate (rules : Rules) (returnReg : Nat) (m : Machine) (s : Snapshot)
    (eval : Evaluator := rejectExpressions) : Except Error Unit :=
  (rules.cfa.recover m eval).bind fun cfa =>
    if cfa = s.cfa then checkColumns rules m cfa eval (s.columns returnReg)
    else .error (.cfaMismatch s.cfa cfa)

/-- Declarative recovery conditions on raw observations. Arithmetic is over
integers, so a negative address cannot alias zero. -/
def Machine.RegisterHolds (m : Machine) (r v : Nat) : Prop :=
  m.reg r = some v ∧ v < m.width.limit

def Machine.WordHolds (m : Machine) (a v : Nat) : Prop :=
  a + m.width.bytes ≤ m.width.limit ∧ m.load a = some v ∧ v < m.width.limit

def Width.Displaced (w : Width) (base : Nat) (d : Int) (v : Nat) : Prop :=
  base < w.limit ∧ (base : Int) + d = (v : Int) ∧ v < w.limit

def CfaRule.Holds (rule : CfaRule) (m : Machine) (eval : Evaluator) (v : Nat) : Prop :=
  match rule with
  | .undefined => False
  | .base r d => ∃ b, m.RegisterHolds r b ∧ m.width.Displaced b d v
  | .expression e => eval m none e = .ok v ∧ v < m.width.limit

def Rule.Holds (rule : Rule) (m : Machine) (cfa r : Nat) (eval : Evaluator) (v : Nat) : Prop :=
  match rule with
  | .undefined => False
  | .sameValue => m.RegisterHolds r v
  | .register src => m.RegisterHolds src v
  | .offset d => ∃ a, m.width.Displaced cfa d a ∧ m.WordHolds a v
  | .valOffset d => m.width.Displaced cfa d v
  | .expression e => ∃ a, eval m (some cfa) e = .ok a ∧ m.WordHolds a v
  | .valExpression e => eval m (some cfa) e = .ok v ∧ v < m.width.limit

/-- Truth for a finite projection of an independently supplied previous frame. -/
def Agrees (rules : Rules) (returnReg : Nat) (m : Machine) (s : Snapshot)
    (eval : Evaluator := rejectExpressions) : Prop :=
  rules.cfa.Holds m eval s.cfa ∧
    ∀ p ∈ s.columns returnReg, (rules.reg p.1).Holds m s.cfa p.1 eval p.2

end Silmaril.Dwarf.Frame
