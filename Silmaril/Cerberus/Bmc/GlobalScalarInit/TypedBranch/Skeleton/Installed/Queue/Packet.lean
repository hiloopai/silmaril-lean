module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Defs

/-! Lossless S-expression transcription by recurring printer shapes. All
orders and let bindings are retained for comparison to the raw files. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Packet

open Silmaril.Logic.Smt SE

def app (n : String) (args : List SE) : SE := .list (.atom n :: args)
def un (n : String) (x : SE) := app n [x]
def bin (n : String) (x y : SE) := app n [x,y]
def eqn := bin "="
def bit (b : Bool) := SE.atom (if b then "true" else "false")
def ev : Event → SE
  | .e0 => .atom "|#E_0|"
  | .e1 => .atom "|#E_1|"
  | .e2 => .atom "|#E_2|"
  | .e3 => .atom "|#E_3|"
  | .e4 => .atom "|#E_4|"
  | .e5 => .atom "|#E_5|"
  | .e6 => .atom "|#E_6|"

abbrev Pair := Event × Event

def decl (name : String) (args : List SE) (ty : String) (b : SE) :=
  app "define-fun" [.atom name,.list args,.atom ty,b]

def arg (n : String) := un n (.atom "Event")
def onEvent (n s : String) := decl n [arg "x!0"] s
def relation (n : String) := decl n [arg "x!0",arg "x!1"] "Bool"

def cases1 (xs : List (Event × SE)) (z : SE) : SE :=
  xs.foldr (fun (e,v) r => app "ite" [eqn (.atom "x!0") (ev e),v,r]) z

def cases2 (xs : List Pair) (v : Bool) : SE :=
  xs.foldr (fun (a,b) r => app "ite" [bin "and" (eqn (.atom "x!0") (ev a))
    (eqn (.atom "x!1") (ev b)),bit v,r]) (bit (!v))

open Event

def allocated (n : String) := decl n [] "Ptr_PNVI"
  (bin "ptr_pnvi" (.atom "1") (un "addr_pnvi" (.atom "67488")))

def neg (n : String) := un "-" (.atom n)

def display : Rows := [
  (4,decl "base_addr_1!138" [] "Addr_PNVI" (un "addr_pnvi" (.atom "67488"))),
  (7,allocated "_501_518!79"), (8,allocated "?_483!71"),
  (34,decl "_502_546!107" [] "Ptr_PNVI" (.atom "null_pnvi")),
  (37,allocated "_504_558!119"), (38,allocated "_509_511!72"),
  (40,decl "_488_545!106" [] "Bool" (bit false)),
  (53,decl "|align_multiplier: 1!186|" [] "Int" (.atom "16872")),
  (81,allocated "_506_570!131"),
  (93,relation "asw!151" (bit false)),
  (94,onEvent "co_clk!153" "Int" (cases1 [(e5,.atom "3"),(e2,.atom "2"),(e0,.atom "0")] (.atom "1"))),
  (95,relation "crit!146" (bit false)),
  (96,onEvent "addr!159" "Addr_PNVI" (cases1 [(e4,un "addr_pnvi" (.atom "67484"))]
    (un "addr_pnvi" (.atom "67488")))),
  (102,relation "ctrl_dep!147" (cases2 [(e3,e5),(e3,e4)] true)),
  (103,onEvent "guard!162" "Bool" (cases1 [(e4,bit false)] (bit true))),
  (104,onEvent "aid!164" "Int" (cases1 [(e1,.atom "1"),(e2,.atom "2"),(e3,.atom "3"),
    (e4,.atom "4"),(e5,.atom "5"),(e6,.atom "6")] (.atom "0"))),
  (105,relation "data_dep!148" (bit false)),
  (112,onEvent "rf_inv!155" "Event" (cases1 [(e6,ev e5)] (ev e2))),
  (114,relation "psc!167" (bit false)),
  (119,relation "addr_dep!149" (bit false)),
  (123,onEvent "sb_rf!184" "Int" (cases1 [(e6,.atom "0"),(e5,neg "1"),(e2,neg "3"),
    (e1,neg "4"),(e0,neg "5")] (neg "2"))),
  (126,onEvent "memord!160" "MemordType" (.atom "NA")),
  (129,relation "sb!183" (cases2 [(e5,e6),(e3,e6),(e3,e5),(e2,e6),(e2,e5),(e2,e3),
    (e1,e6),(e1,e5),(e1,e3),(e1,e2),(e0,e6),(e0,e5),(e0,e3),(e0,e2),(e0,e1)] true)),
  (131,onEvent "tid!163" "Int" (cases1 [(e0,neg "1")] (.atom "0"))),
  (132,onEvent "etype!161" "EventType" (cases1 [(e3,.atom "Load"),(e6,.atom "Load")] (.atom "Store"))),
  (133,onEvent "addr_max!158" "Addr_PNVI" (cases1 [(e4,un "addr_pnvi" (.atom "67487"))]
    (un "addr_pnvi" (.atom "67491")))),
  (134,relation "same_loc!154" (cases2 [(e5,e4),(e4,e5),(e4,e2),(e4,e1),(e4,e0),(e2,e4),
    (e1,e4),(e0,e4),(e3,e4),(e4,e6),(e4,e3),(e6,e4)] false)),
  (137,relation "po!152" (cases2 [(e1,e6),(e1,e5),(e1,e4),(e1,e3),(e1,e2),(e2,e6),(e2,e5),
    (e2,e4),(e2,e3),(e5,e6),(e4,e6),(e3,e6),(e3,e5),(e3,e4)] true))]

def table := (interpret display).getD []

def pairs (xs ys : List Event) := xs.flatMap fun a => ys.map (a,·)

def grid := pairs events.reverse events.reverse
def atSlots (i : Nat) (xs : List SE) : Rows := xs.zipIdx i |>.map Prod.swap

def facts (n : String) (positive : List Pair) : List SE :=
  let row := fun (v : Bool) (a,b) => eqn (bin n (ev a) (ev b)) (bit v)
  positive.map (row true) ++ (grid.filter (!positive.contains ·)).map (row false)

def dependencies := atSlots 179 (facts "addr_dep!149" [] ++ facts "data_dep!148" [] ++
  facts "ctrl_dep!147" [(e3,e5),(e3,e4)] ++
  facts "po!152" [(e1,e6),(e1,e5),(e1,e4),(e1,e3),(e1,e2),(e2,e6),(e2,e5),(e2,e4),
    (e2,e3),(e5,e6),(e4,e6),(e3,e6),(e3,e5),(e3,e4)] ++ facts "asw!151" [])

def writers := [e5,e4,e2,e1,e0]
def readers := [e6,e3]
def active := un "guard!162"
def loc := bin "same_loc!154"
def co := un "co_clk!153"
def a1 := SE.atom "a!1"
def a2 := SE.atom "a!2"

def bind1 (x body : SE) := bin "let" (.list [.list [a1,x]]) body

def coherence := atSlots 426 (((pairs writers writers).map fun (i,j) =>
  let x := ev i
  let y := ev j
  bin "=>" (app "and" [active x,active y,un "not" (eqn x y),loc x y])
    (un "not" (eqn (co x) (co y)))) ++
  events.map fun i => bin (if i == e0 then "=" else ">") (co (ev i)) (.atom "0"))

def pointer : Event → SE
  | .e0 => bin "ptr_pnvi" (.atom "1") (.atom "base_addr_1!138")
  | .e1 => .atom "_509_511!72"
  | .e2 => .atom "?_483!71"
  | .e3 => .atom "_501_518!79"
  | .e4 => .atom "_502_546!107"
  | .e5 => .atom "_504_558!119"
  | .e6 => .atom "_506_570!131"

def field (n : String) (rhs : Event → SE) :=
  events.map fun i => eqn (un n (ev i)) (rhs i)

def base := un "addr!159"
def last := un "addr_max!158"
def index := un "get_index_pnvi"
def selectAddr (i : Event) := un "get_addr" (pointer i)

def maximum (i : Event) : SE :=
  let plus := bin "+" (index (selectAddr i)) (.atom "3")
  if i == e0 then bind1 plus (eqn (last (ev i)) (un "addr_pnvi" a1))
  else bind1 (un "addr_pnvi" plus) (eqn (last (ev i)) a1)

def fields := atSlots 458 (
  (events.zip ["0","1","2","3","4","5","6"]).map (fun (i,n) => eqn (un "aid!164" (ev i)) (.atom n)) ++
  field "tid!163" (fun i => if i == e0 then neg "1" else .atom "0") ++
  field "guard!162" (fun i => match i with
    | .e4 => .atom "_488_545!106"
    | .e5 => un "not" (.atom "_488_545!106")
    | _ => bit true) ++
  field "etype!161" (fun i => if readers.contains i then .atom "Load" else .atom "Store") ++
  field "addr!159" selectAddr ++ events.map maximum ++ field "memord!160" (fun _ => .atom "NA"))

def within (w r : SE) := bin "and"
  (bin "<=" (index (base w)) (index (base r))) (bin "<=" (index (base r)) (index (last w)))

def overlaps (i j : Event) : SE :=
  let x := ev i
  let y := ev j
  if i == j then bind1 (within y x) (eqn (loc x y) (bin "or" a1 a1))
  else bin "let" (.list [.list [a1,within y x],.list [a2,within x y]])
    (eqn (loc x y) (bin "or" a1 a2))

def locations := atSlots 514 (
  (pairs readers readers).map (fun (i,j) => eqn (loc (ev i) (ev j)) (eqn (base (ev i)) (base (ev j)))) ++
  (pairs writers writers).map (fun (i,j) => overlaps i j) ++
  (pairs writers readers).map (fun (w,r) => bind1 (within (ev w) (ev r)) (eqn (loc (ev w) (ev r)) a1)) ++
  (pairs readers writers).map (fun (r,w) => bind1 (within (ev w) (ev r)) (eqn (loc (ev r) (ev w)) a1)))

def critical := atSlots 563 (facts "crit!146" [])

def clock (name : String) (x y r : SE) :=
  bin "=>" (app "and" [active x,active y,r]) (bin "<" (un name x) (un name y))

def sbRf := atSlots 612 (grid.map fun (i,j) =>
  let x := ev i
  let y := ev j
  let ty := un "etype!161" y
  let read := bin "or" (eqn ty (.atom "Load")) (eqn ty (.atom "RMW"))
  bind1 (bin "and" read (eqn (un "rf_inv!155" y) x))
    (clock "sb_rf!184" x y (bin "or" (bin "sb!183" x y) a1)))

def sc := atSlots 661 (grid.map fun (i,j) =>
  clock "sc!185" (ev i) (ev j) (bin "psc!167" (ev i) (ev j)))

def trailer :=
  let z := index (.atom "base_addr_1!138")
  let k := SE.atom "|align_multiplier: 1!186|"
  atSlots 1711 [eqn z (bin "*" (.atom "4") k),bin ">" k (.atom "0"),
    bin "<" (bin "+" z (.atom "4")) (.atom "2147483648")]

def blocks := [dependencies,coherence,fields,locations,critical,sbRf,sc,trailer]
def roots := blocks.flatten

def slots := List.range' 179 245 ++ List.range' 426 81 ++ List.range' 514 196 ++ List.range' 1711 3
def outside := List.range 179 ++ List.range' 424 2 ++ List.range' 507 7 ++ List.range' 710 1001

/-- The repeated trees are in the scalar prefix, outside the truth
certificate. Keep both occurrences of each tester and every literal true. -/
def repeated : Rows :=
  let test := fun (ctor n : String) => SE.list [bin "_" (.atom "is") (.atom ctor),.atom n]
  let row := fun n (left : Bool) =>
    let u := test "unspecified_Int" n
    let b := SE.atom "_488_545!106"
    bind1 (un "not" (bin "and" (un "not" (test "specified_Int" n)) u))
      (app "or" (if left then [b,u,a1] else [u,un "not" b,a1]))
  let first := row "_505_559!120" true
  let second := row "_503_547!108" false
  [101,114,116,129,131,144,154,160,161,162,169,175].map (·,bit true) ++
    [(106,first),(112,first),(121,second),(127,second)]

/-- Also exclude aliases of the additional constructors used here and
the one unprinted function. Earlier inventory checks the other names. -/
def available (defs : List SE) := defs.all fun d => match d with
  | .list (_ :: .atom n :: _) =>
    let key := if n.startsWith "|" then (n.drop 1 |>.dropEnd 1).toString else n
    !["sc!185","NA","RMW"].contains key
  | _ => false

def attach (ins gen defs : List SE) : Option Tape :=
  if available defs && matchesRows (defs[·]?) display && matchesRows (ins[·]?) repeated &&
      matchesRows (ins[·]?) roots then connect ins gen defs else none

structure Accepted (ins gen defs : List SE) (t : Tape) : Prop where
  fresh : available defs = true
  earlier : connect ins gen defs = some t
  installed : Attached (ins[·]?) roots
  duplicates : Attached (ins[·]?) repeated
  model : Attached (defs[·]?) display
  truth : ∀ i ∈ slots, ∃ r, ins[i]? = some r ∧ TrueAt table chosen r

/-- Projection to the observable part of a cell. The selected signature
has no loaded-value definitions. The inverse result is an evaluated aid. -/
structure Cell where
  allocation : Int
  index : Int
  offset : Int
  lo : Int
  hi : Int
  writer : Option Int
  deriving DecidableEq

structure Row where
  aid : Int
  tid : Int
  read : Bool
  clock : Int
  cell : Option Cell
  deriving DecidableEq

def value (fs : Table) (c : Extension) (s : Ty) (r : SE) : Option s.Val := do
  let t ← expect s (← reify fs [] 24 r)
  return t.eval c .e0 .e0

def observe (fs : Table) (c : Extension) (i : Event) : Option Row := do
  let x := ev i
  let v := value fs c
  let ty ← v .kind (un "etype!161" x)
  guard ((ty == .load || ty == .store) && (← v .order (un "memord!160" x)) == 0)
  let cell ← if ← v .bool (active x) then do
    let .allocated prov addr ← v .ptr (pointer i) | none
    let origin ← v .addr (.atom "base_addr_1!138")
    let writer ← if ty == .load then
        some <$> v .int (un "aid!164" (un "rf_inv!155" x)) else pure none
    pure (some (⟨prov,addr.index,addr.index - origin.index,
      (← v .addr (base x)).index,(← v .addr (last x)).index,writer⟩ : Cell))
  else pure none
  return ⟨← v .int (un "aid!164" x),← v .int (un "tid!163" x),ty == .load,
    ← v .int (co x),cell⟩

def readout (fs : Table) (c : Extension) := events.mapM (observe fs c)

def observed : List Row :=
  let span := fun w => some (⟨1,67488,0,67488,67491,w⟩ : Cell)
  [⟨0,-1,false,0,span none⟩,⟨1,0,false,1,span none⟩,⟨2,0,false,2,span none⟩,
   ⟨3,0,true,1,span (some 2)⟩,⟨4,0,false,1,none⟩,⟨5,0,false,3,span none⟩,
   ⟨6,0,true,1,span (some 5)⟩]

def counter : Extension := {chosen with pnvi := alternative}

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Packet
