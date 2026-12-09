module

public import Paths.Observation

/-! Serialize the scalar fragment actually used by this fixture. Every
temporary denotes a zero-extended word. Keep the full count for shifts. -/

@[expose] public section

open Silmaril.Machine.BNIL

namespace Paths.SMT

def bv (v : UInt64) : String := s!"(_ bv{v} 64)"

def narrow (w : Nat) (a : String) : String :=
  if w == 64 then a else s!"(bvand {a} {bv (mask w (~~~0))})"

def signed (w : Nat) (a : String) : String :=
  if w == 64 then a else s!"((_ sign_extend {64-w}) ((_ extract {w-1} 0) {a}))"

def binary (op : Binary) (w : Nat) (a b : String) : Result String := do
  let bit (c : String) := s!"(ite {c} {bv 1} {bv 0})"
  match op with
  | .add => return narrow w s!"(bvadd {a} {b})"
  | .sub => return narrow w s!"(bvsub {a} {b})"
  | .and => return s!"(bvand {a} {b})"
  | .or => return s!"(bvor {a} {b})"
  | .shl => return narrow w s!"(bvshl {a} {b})"
  | .lshr => return s!"(bvlshr {a} {b})"
  | .eq => return bit s!"(= {a} {b})"
  | .ne => return bit s!"(distinct {a} {b})"
  | .ule => return bit s!"(bvule {a} {b})"
  | .ugt => return bit s!"(bvugt {a} {b})"
  | .sge => return bit s!"(bvsge {signed w a} {signed w b})"
  | _ => throw s!"unsupported scalar operation {repr op}"

structure Circuit where
  names : Std.HashMap String String := {}
  defs : Array String := #[]
  nodes : Array (String × Expr) := #[]

abbrev Emit := StateT Circuit Result

def bindTerm (e : Expr) (rhs : String) : Emit String := do
  let c ← get
  if let some name := c.names[rhs]? then return name
  let name := s!"v{c.nodes.size}"
  let line := s!"(define-fun {name} () (_ BitVec 64) {rhs})"
  set (⟨c.names.insert rhs name, c.defs.push line, c.nodes.push (name, e)⟩ : Circuit)
  return name

def term : Expr → Emit String
  | .literal w v => return bv (mask w v)
  | .var 64 0 => return "x"
  | e@(.cast kind w a) => do
    let v ← term a
    bindTerm e (narrow w (if kind == .sext then signed a.width v else v))
  | e@(.binary op a b) => do
    let lhs ← term a
    let rhs ← term b
    bindTerm e (← liftM (binary op a.width lhs rhs))
  | _ => throw "unsupported symbolic expression"

def emitClaim (g : Claim) : Emit String := do
  liftM (g.lhs.validate 1)
  liftM (g.rhs.validate 1)
  return s!"  (= {← term g.lhs} {← term g.rhs}) ; {g.label}"

/-- Check SMT transfer against BNIL.eval on every distinct emitted subterm.
    This is separate from the unrestricted search for a counterexample. -/
def sample (c : Circuit) (x : UInt64) : Result String := do
  let eqs ← c.nodes.mapM fun (name, e) => do
    return s!"(= {name} {bv (← atInput x e)})"
  return s!"(=> (= x {bv x}) (and {String.intercalate " " eqs.toList}))"

def query (name : String) (lo hi : UInt64) (goals : Array Claim)
    (fault : Option UInt64) : Result String := do
  let (eqs, circuit) ← (goals.mapM emitClaim).run {}
  unless !eqs.isEmpty && !circuit.nodes.isEmpty do throw "empty path query"
  let samples ← [lo, lo + (hi-lo)/2, hi].mapM (sample circuit)
  let unique := match fault with
    | none => ""
    | some x => s!"(assert (distinct x {bv x}))\n(check-sat) ; another counterexample?"
  return String.intercalate "\n" [
    "(reset)", "(set-logic QF_BV)", s!"(echo \"{name}\")",
    "(declare-fun x () (_ BitVec 64))",
    s!"(assert (and (bvuge x {bv lo}) (bvule x {bv hi})))",
    "(check-sat) ; nonempty band",
    String.intercalate "\n" circuit.defs.toList,
    "(push 1)", "(assert (not (and", String.intercalate "\n" eqs.toList,
    ")))", "(check-sat) ; any divergent guard, address or observation?", unique, "(pop 1)",
    "(assert (not (and", String.intercalate "\n" samples, ")))",
    "(check-sat) ; any disagreement with concrete subterm values?", ""]

end Paths.SMT
