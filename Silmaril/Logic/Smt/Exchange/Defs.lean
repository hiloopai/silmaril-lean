module

public import Silmaril.Logic.Smt.Defs
public import Silmaril.Logic.Smt.SExpr.Writer.Defs

@[expose] public section

namespace Silmaril.Logic.Smt.Exchange

/-- Conservative unquoted names: ASCII lowercase letters, digits and
underscores, with either an underscore or the numeric `w` slot spelling. -/
def nameSupported (s : String) : Bool :=
  let letter := fun c : Char => 'a' ≤ c && c ≤ 'z'
  let digit := fun c : Char => '0' ≤ c && c ≤ '9'
  match s.toList with
  | [] => false
  | c :: cs => letter c && cs.all (fun x => letter x || digit x || x == '_') &&
      (cs.contains '_' || (c == 'w' && !cs.isEmpty && cs.all digit))

def operator (op : Op) : Option String :=
  match op with
  | .not | .and | .or | .imp | .xor | .eq | .distinct | .ite
  | .add | .sub | .le | .lt | .ge | .gt =>
    (opTable.find? (fun d => d.2 == op)).map Prod.fst
  | _ => none

mutual
/-- `Term.int` contains a `Nat`, so it can only emit an unsigned numeral.
Use the unary `Op.sub` application to represent a negative integer. A raw
variable named like `-7` is rejected by `nameSupported`, not printed as an atom. -/
def term : Term → Option SE
  | .var x => if nameSupported x then some (.atom x) else none
  | .bool b => some (.atom (if b then "true" else "false"))
  | .int n => some (.atom (toString n))
  | .bv .. => none
  | .app op args => do
    let name ← operator op
    let as ← arguments args
    return .list (.atom name :: as)
def arguments : Args → Option (List SE)
  | .nil => some []
  | .cons t ts => do
    let f ← term t
    return f :: (← arguments ts)
end

def command : Cmd → Option SE
  | .declare x ty => do
    if !nameSupported x then none else
      let s ← match ty with | .bool => some "Bool" | .int => some "Int" | .bv _ => none
      return .list [.atom "declare-const", .atom x, .atom s]
  | .assert t => return .list [.atom "assert", ← term t]
  | .checkSat => some (.list [.atom "check-sat"])
  | _ => none

/-- This transport accepts only a declaration prefix, an assertion block,
and one final `check-sat`. `Script.wellSorted` alone uses all declarations,
including those that might not yet be in scope at an earlier assertion. -/
def ordered (s : Script) : Bool :=
  let afterDecls := s.cmds.dropWhile fun | .declare .. => true | _ => false
  let afterAsserts := afterDecls.dropWhile fun | .assert _ => true | _ => false
  afterAsserts == [.checkSat]

def forms (s : Script) : Option (List SE) :=
  if ordered s then s.cmds.mapM command else none

def checkedBytes (s : Script) (fs : List SE) : Option (List UInt8) :=
  let bs := SExpr.Writer.renderForms fs
  if Script.ofBytes? bs = some s then some bs else none

/-- Serialize a Bool/Int declaration prefix, assertions and a final `check-sat`.
Check exact byte round-trip with the ordinary reader, which also checks
command well-formedness and sorts. No bit-vectors or division semantics. -/
def emit (s : Script) : Option (List UInt8) := do
  checkedBytes s (← forms s)

/-- The parser's representation of the request, including protocol commands. -/
def requestScript (s : Script) (values : Bool) : Script :=
  ⟨[.setLogic "QF_LIA"] ++ (if values then [.ignored "set-option"] else []) ++ s.cmds ++
    (if values then [.ignored "get-value"] else [])⟩

/-- An SMT-LIB QF_LIA request; optional model acquisition asks for **all**
declared symbols. Check the byte round-trip of the complete request. -/
def request (s : Script) (values : Bool) : Option (List UInt8) := do
  let fs ← forms s
  let logic := SE.list [.atom "set-logic", .atom "QF_LIA"]
  if values then
    if s.decls.isEmpty then none else
      let enable := SE.list [.atom "set-option", .atom ":produce-models", .atom "true"]
      let get := SE.list [.atom "get-value", .list (s.decls.map fun d => .atom d.1)]
      checkedBytes (requestScript s true) (logic :: enable :: fs ++ [get])
  else checkedBytes (requestScript s false) (logic :: fs)

def decimal (s : String) : Option Nat := do
  let n ← s.toNat?
  if toString n == s then some n else none

def value : SE → Option Val
  | .atom "true" => some (.bool true)
  | .atom "false" => some (.bool false)
  | .atom a => (decimal a).map fun n => .int n
  | .list [.atom "-", .atom a] => (decimal a).map fun n => .int (-(n : Int))
  | _ => none

def row : SE → Option (String × Val)
  | .list [.atom x, v] => (value v).map (x, ·)
  | _ => none

abbrev Values := List (String × Val)

def modelOf (rows : Values) : Model := fun x => (rows.lookup x).getD (.bool false)

/-- No duplicated or additional keys and no missing or incorrectly sorted
value for any declared name. Order in the reply is irrelevant. -/
def covered (s : Script) (rows : Values) : Bool :=
  Script.wellFormed.nodup (rows.map Prod.fst) && rows.length == s.decls.length &&
    s.decls.all fun (x, ty) => match rows.lookup x with
      | some v => v.hasSort ty
      | none => false

/-- Data from the solver is only used after coverage and semantic validation. -/
structure CheckedModel (s : Script) where
  values : Values
  coverage : covered s values = true
  holds : s.Holds (modelOf values)

def CheckedModel.model {s : Script} (r : CheckedModel s) : Model := modelOf r.values

/-- Accept exactly `sat` plus a `get-value` list, decode literal values, then
independently evaluate the full original script in the acquired model. -/
def decode (s : Script) (bs : List UInt8) : Option (CheckedModel s) := do
  let [.atom "sat", .list entries] ← readForms bs | none
  let rows ← entries.mapM row
  if !s.wellFormed then none else
    if h : covered s rows then
      if hs : s.Holds (modelOf rows) then some ⟨rows, h, hs⟩ else none
    else none

/-- Recognize the external status only. This is not an UNSAT proof checker. -/
def reportsUnsat (bs : List UInt8) : Bool :=
  match readForms bs with | some [.atom "unsat"] => true | _ => false

end Silmaril.Logic.Smt.Exchange
