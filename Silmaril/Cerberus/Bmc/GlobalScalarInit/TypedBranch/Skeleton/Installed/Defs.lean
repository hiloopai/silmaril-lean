module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Defs
public import Silmaril.Cerberus.Bmc.SameLoc.Defs

/-! Ordered printer occurrences at the first SAT cut of prefix-model-v1.
Only the two selected roots and their displayed dependencies are interpreted. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed

open Silmaril.Logic.Smt SameLoc PostPopVC.Body1

/-- Printer subset. Keep both bars in the atom. Quoted symbols in this dump
contain spaces, double quotes and parentheses. No strings, comments or escapes. -/
def scan : List Char → Bool → List Char → List Tok → Option (List Tok)
  | [], true, _, _ => none
  | [], false, cs, ts => some (flush cs ts).reverse
  | c :: rest, quoted, cs, ts =>
    if c == '|' then
      if quoted || cs.isEmpty then scan rest (!quoted) (c :: cs) ts else none
    else if quoted then
      if c == '\\' || c.toNat < 32 || c.toNat > 126 then none
      else scan rest true (c :: cs) ts
    else if c == '(' then scan rest false [] (.lp :: flush cs ts)
    else if c == ')' then scan rest false [] (.rp :: flush cs ts)
    else if c.isWhitespace then scan rest false [] (flush cs ts)
    else if c == '"' || c == ';' || c.toNat < 32 || c.toNat > 126 then none
    else if cs.head? == some '|' then none
    else scan rest false (c :: cs) ts

def read (text : String) : Option (List SE) := do
  build (← scan text.toList false [] []) [[]]

def one (text : String) : Option SE := do
  let [x] ← read text | none
  return x

/-- Sparse projection. Missing indices stay absent. No sorting or deduplication. -/
structure Tape where
  installed : Nat → Option SE
  generic : Nat → Option SE
  display : Nat → Option SE

def lookup (rows : List (Nat × String)) (i : Nat) : Option SE :=
  (rows.lookup i).bind one

def baseText := "(= (addr!159 |#E_4|) (get_addr _502_546!107))"

def maxText := "(let ((a!1 (addr_pnvi (+ (get_index_pnvi (get_addr _502_546!107)) 3))))
  (= (addr_max!158 |#E_4|) a!1))"

/-- Zero-based define-fun positions in the displayed interpretation. -/
def definitions := [
  (34, "(define-fun _502_546!107 () Ptr_PNVI
  null_pnvi)"),
  (94, "(define-fun co_clk!153 ((x!0 Event)) Int
  (ite (= x!0 |#E_5|) 3
  (ite (= x!0 |#E_2|) 2
  (ite (= x!0 |#E_0|) 0
    1))))"),
  (96, "(define-fun addr!159 ((x!0 Event)) Addr_PNVI
  (ite (= x!0 |#E_4|) (addr_pnvi 67484)
    (addr_pnvi 67488)))"),
  (103, "(define-fun guard!162 ((x!0 Event)) Bool
  (ite (= x!0 |#E_4|) false
    true))"),
  (104, "(define-fun aid!164 ((x!0 Event)) Int
  (ite (= x!0 |#E_1|) 1
  (ite (= x!0 |#E_2|) 2
  (ite (= x!0 |#E_3|) 3
  (ite (= x!0 |#E_4|) 4
  (ite (= x!0 |#E_5|) 5
  (ite (= x!0 |#E_6|) 6
    0)))))))"),
  (132, "(define-fun etype!161 ((x!0 Event)) EventType
  (ite (= x!0 |#E_3|) Load
  (ite (= x!0 |#E_6|) Load
    Store)))"),
  (133, "(define-fun addr_max!158 ((x!0 Event)) Addr_PNVI
  (ite (= x!0 |#E_4|) (addr_pnvi 67487)
    (addr_pnvi 67491)))")]

def recorded : Tape :=
  ⟨lookup [(490,baseText),(497,maxText)], lookup [(311,baseText),(318,maxText)], lookup definitions⟩

/-- Constructor symbols only. The aid function is interpreted separately. -/
inductive Event where
  | e0 | e1 | e2 | e3 | e4 | e5 | e6
  deriving DecidableEq

def event : SE → Option Event
  | .atom "|#E_0|" => some .e0
  | .atom "|#E_1|" => some .e1
  | .atom "|#E_2|" => some .e2
  | .atom "|#E_3|" => some .e3
  | .atom "|#E_4|" => some .e4
  | .atom "|#E_5|" => some .e5
  | .atom "|#E_6|" => some .e6
  | _ => none

inductive Kind where
  | load | store
  deriving DecidableEq

/-- Ordered, first-match semantics including the final else branch. -/
inductive Cases (α : Type) where
  | leaf (v : α)
  | branch (test : Event) (yes : α) (no : Cases α)
  deriving DecidableEq

def Cases.apply {α : Type} (e : Event) : Cases α → α
  | .leaf v => v
  | .branch t yes no => if e = t then yes else no.apply e

def casesOf {α : Type} (value : SE → Option α) : Nat → SE → Option (Cases α)
  | 0, _ => none
  | n+1, .list [.atom "ite",.list [.atom "=",.atom "x!0",t],y,z] => do
    return .branch (← event t) (← value y) (← casesOf value n z)
  | _+1, x => .leaf <$> value x

def unary {α : Type} (name sort : String) (value : SE → Option α) (form : Option SE) :
    Option (Cases α) := do
  let some (.list [.atom "define-fun",.atom f,.list [.list [.atom "x!0",.atom "Event"]],
    .atom s,body]) := form | none
  guard (f == name && s == sort)
  casesOf value 8 body

def numeral : SE → Option Int
  | .atom s => Int.ofNat <$> digits 10 decVal s.toList
  | _ => none

def address : SE → Option Address
  | .list [.atom "addr_pnvi",n] => Address.mk <$> numeral n
  | _ => none

structure Display where
  ptr : Pointer Address
  clock : Cases Int
  base : Cases Address
  active : Cases Bool
  aid : Cases Int
  kind : Cases Kind
  last : Cases Address

def positions := [34,94,96,103,104,132,133]

def model (rows : List (Option SE)) : Option Display := do
  let [some (.list [.atom "define-fun",.atom "_502_546!107",.list [],.atom "Ptr_PNVI",
    .atom "null_pnvi"]),clock,base,active,aid,kind,last] := rows | none
  let flag : SE → Option Bool
    | .atom "true" => some true
    | .atom "false" => some false
    | _ => none
  let role : SE → Option Kind
    | .atom "Load" => some .load
    | .atom "Store" => some .store
    | _ => none
  return ⟨.null,← unary "co_clk!153" "Int" numeral clock,
    ← unary "addr!159" "Addr_PNVI" address base,← unary "guard!162" "Bool" flag active,
    ← unary "aid!164" "Int" numeral aid,← unary "etype!161" "EventType" role kind,
    ← unary "addr_max!158" "Addr_PNVI" address last⟩

def Tape.model (t : Tape) := Installed.model (positions.map t.display)

/-- The only omitted coordinates used by this signature. The pointer's
allocated case is fixed by its constructor, even in a counter-completion. -/
structure Completion where
  nullIndex : Int
  fnIndex : Int

def Completion.getAddr (c : Completion) : Pointer Address → Address :=
  Pointer.address fun p => ⟨if p.isNull then c.nullIndex else c.fnIndex⟩

/-- Address fragment with one possible address variable. The offset node
retains the constructor, integer addition and index projection as a unit. -/
inductive Addr (α : Type) where
  | base (e : Event)
  | last (e : Event)
  | selectPtr
  | offset (a : Addr α) (bytes : Int)
  | var (x : α)
  deriving DecidableEq

inductive Root where
  | eq (lhs rhs : Addr Empty)
  | letEq (value : Addr Empty) (lhs rhs : Addr Unit)
  deriving DecidableEq

/-- The fragment has one fixed free pointer name and two Event-to-address
functions. `a!1` is available only inside the body of its binding. -/
def term {α : Type} (localVar : Option α) : Nat → SE → Option (Addr α)
  | 0, _ => none
  | _+1, .list [.atom "addr!159",e] => .base <$> event e
  | _+1, .list [.atom "addr_max!158",e] => .last <$> event e
  | _+1, .list [.atom "get_addr",.atom "_502_546!107"] => some .selectPtr
  | n+1, .list [.atom "addr_pnvi",.list [.atom "+",.list [.atom "get_index_pnvi",a],k]] => do
    return .offset (← term localVar n a) (← numeral k)
  | _+1, .atom "a!1" => .var <$> localVar
  | _, _ => none

def decode : SE → Option Root
  | .list [.atom "=",a,b] => do return .eq (← term none 8 a) (← term none 8 b)
  | .list [.atom "let",.list [.list [.atom "a!1",v]],.list [.atom "=",a,b]] => do
    return .letEq (← term none 8 v) (← term (some ()) 8 a) (← term (some ()) 8 b)
  | _ => none

def Addr.eval {α : Type} (m : Display) (c : Completion) (env : α → Address) : Addr α → Address
  | .base e => m.base.apply e
  | .last e => m.last.apply e
  | .selectPtr => c.getAddr m.ptr
  | .offset a k => ⟨(a.eval m c env).index + k⟩
  | .var x => env x

def Root.Holds (m : Display) (c : Completion) : Root → Prop
  | .eq a b => a.eval m c Empty.elim = b.eval m c Empty.elim
  | .letEq v a b =>
    let env := fun _ : Unit => v.eval m c Empty.elim
    a.eval m c env = b.eval m c env

/-- Failed decoding cannot satisfy an assertion. -/
def Holds (t : Tape) (c : Completion) (i : Nat) : Prop :=
  ∃ m r, t.model = some m ∧ (t.installed i >>= decode) = some r ∧ r.Holds m c

/-- Match syntax before interpretation. Replacing a root with a different
true equation, or changing a dead case of a definition, fails this check. -/
def matchesCut (t : Tape) : Bool := decide (
  t.installed 490 = recorded.installed 490 ∧ t.installed 497 = recorded.installed 497 ∧
  t.generic 311 = t.installed 490 ∧ t.generic 318 = t.installed 497 ∧
  positions.map t.display = positions.map recorded.display)

/-- Keep the entire Generic block in order, including repeated terms. -/
abbrev Ordered (ins gen defs : List SE) : Prop :=
  ins.length = 1714 ∧ gen.length = 1532 ∧ defs.length = 138 ∧
  (ins.drop 179).take gen.length = gen

/-- Check the outer definitions for duplicate names, including a quoted
alias of a simple name. Only the seven selected bodies are typechecked. -/
def inventory (defs : List SE) : Option Unit := do
  let names ← defs.mapM fun d => do
    let .list [.atom "define-fun",.atom name,.list _,_,_] := d | none
    return if name.startsWith "|" then (name.drop 1 |>.dropEnd 1).toString else name
  let reserved := ["get_addr","get_index_pnvi","addr_pnvi","ptr_pnvi","null_pnvi","fn_pnvi",
    "Load","Store","#E_0","#E_1","#E_2","#E_3","#E_4","#E_5","#E_6"]
  guard (decide names.Nodup && !names.any reserved.contains)

def connect (ins gen defs : List SE) : Option Tape :=
  let t : Tape := ⟨(ins[·]?), (gen[·]?), (defs[·]?)⟩
  if decide (Ordered ins gen defs) && (inventory defs).isSome && matchesCut t then some t else none

/-- The typed display is checked against the complete selected definitions,
including their formal parameters, nested branches and defaults. -/
def displayed : Display :=
  ⟨.null, .branch .e5 3 (.branch .e2 2 (.branch .e0 0 (.leaf 1))),
   .branch .e4 ⟨67484⟩ (.leaf ⟨67488⟩), .branch .e4 false (.leaf true),
   .branch .e1 1 (.branch .e2 2 (.branch .e3 3 (.branch .e4 4 (.branch .e5 5
     (.branch .e6 6 (.leaf 0)))))), .branch .e3 .load (.branch .e6 .load (.leaf .store)),
   .branch .e4 ⟨67487⟩ (.leaf ⟨67491⟩)⟩

structure Certificate (t : Tape) : Prop where
  baseSyntax : t.installed 490 = recorded.installed 490
  maxSyntax : t.installed 497 = recorded.installed 497
  modelSyntax : positions.map t.display = positions.map recorded.display
  baseOccurrence : t.installed 490 = t.generic 311
  maxOccurrence : t.installed 497 = t.generic 318
  baseRoot : (t.installed 490 >>= decode) = some (.eq (.base .e4) .selectPtr)
  maxRoot : (t.installed 497 >>= decode) =
    some (.letEq (.offset .selectPtr 3) (.last .e4) (.var ()))
  interpretation : t.model = some displayed

/-- View shared with the observer. On inactive Events the printed address
functions still have values, but the observer returns no span. -/
structure Observation where
  aid : Int
  kind : Kind
  clock : Int
  span : Option (Int × Int)
  deriving DecidableEq

def Display.observe (m : Display) (e : Event) : Observation :=
  ⟨m.aid.apply e,m.kind.apply e,m.clock.apply e,
    if m.active.apply e then some ((m.base.apply e).index,(m.last.apply e).index) else none⟩

def events : List Event := [.e0,.e1,.e2,.e3,.e4,.e5,.e6]

def satisfying : Completion := ⟨67484,0⟩
def alternative : Completion := ⟨0,0⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed
