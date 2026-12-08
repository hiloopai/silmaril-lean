module

public import Silmaril.Machine.BNIL.VeIRPlan

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

open VeIRCore

/-- Lowering validates the source widths before constructing templates. -/
def exprWidth (n : Nat) : Width :=
  if h : 0 < n ∧ n ≤ 64 then ⟨n, h.1, h.2⟩ else w64

/-- Select an in-range count *before* the LLVM shift, even if this operation
    occurs in an unselected expression. The sign fill implements BNIL's
    arithmetic overshift. -/
def checkedShift {w rw : Width} (op : BinOp) (a : Scalar w) (b : Scalar rw) : Scalar w :=
  if shortShift rw.bits w.bits then
    .bin op a (.resize w false b)
  else
    let count := Scalar.resize w64 false b
    let ok := Scalar.cmp .ult count (num w.bits)
    let safe := Scalar.mux ok count (num 0)
    let shifted := Scalar.bin op a (.resize w false safe)
    let zero := Scalar.lit w 0
    let fill := if op = .ashr then
      Scalar.mux (.cmp .slt a zero) (.lit w (~~~0)) zero
    else zero
    .mux ok shifted fill

def binaryCode (op : Binary) (l r : Nat) (a : Scalar (exprWidth l)) (b : Scalar (exprWidth r)) :
    Scalar (exprWidth (if op.comparison then 1 else l)) :=
  let w := exprWidth l
  let dest := exprWidth (if op.comparison then 1 else l)
  if op.comparison then
    .resize dest false (.cmp (predicate op) a (.resize w false b))
  else if (opcode op).isShift then
    .resize dest false (checkedShift (opcode op) a b)
  else
    .resize dest false (.bin (opcode op) a (.resize w false b))

/-- Each local has an initialized i64 backing word, including locals with a
    clear validity flag. All numeric computations can therefore be speculative. -/
def scalar (base : Nat) : (e : Expr) → Scalar (exprWidth e.width)
  | .literal bits value => .lit (exprWidth bits) value
  | .var bits slot => .resize (exprWidth bits) false (cell (valSlot base slot))
  | .unary .not a => .bin .xor (scalar base a) (.lit (exprWidth a.width) (~~~0))
  | .binary op a b => binaryCode op a.width b.width (scalar base a) (scalar base b)
  | .cast kind bits a => .resize (exprWidth bits) (kind == .sext) (scalar base a)
  | .select c y n =>
    .mux (.resize w1 false (scalar base c)) (scalar base y)
      (.resize (exprWidth y.width) false (scalar base n))

def word (base : Nat) (e : Expr) : Word := .resize w64 false (scalar base e)
def test (base : Nat) (e : Expr) : Bit := .cmp .ne (scalar base e) (.lit _ 0)

/-- Propagate only the selected arm's validity. Reading an undefined local
    therefore traps exactly when its value is demanded by the source. -/
def defined (base : Nat) : Expr → Bit
  | .literal .. => .lit w1 1
  | .var _ slot => .cmp .ne (cell (initSlot base slot)) (num 0)
  | .unary _ a | .cast _ _ a => defined base a
  | .binary _ a b => .bin .and (defined base a) (defined base b)
  | .select c y n => .bin .and (defined base c)
      (.mux (test base c) (defined base y) (defined base n))

/-- Enter a call only if every argument is defined. -/
def argsDefined (base : Nat) : List Expr → Bit
  | [] => .lit w1 1
  | e :: es => .bin .and (defined base e) (argsDefined base es)

/-- Store events carry the word narrowed to the transfer size in bytes. -/
def payload (base width : Nat) (e : Expr) : Word :=
  .bin .and (word base e) (.lit w64 (mask (8 * width) (~~~0)))

end Silmaril.Machine.BNIL.VeIR.Plan
