module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Thms

/-! Ordered printed relation equations of the same installed queue.
The constructors below transcribe syntax, including the printer's shared
subexpressions. Interpretation uses the original typed queue semantics. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations
open Silmaril.Logic.Smt Packet Event

/-- New display positions. Keep case order even for extensionally equal
functions, in particular the two different hb declarations. -/
def additional : Rows := [
  (97,relation "conflict!166" (cases2 [(e4,e0),(e0,e4),(e6,e6),(e6,e4),(e6,e3),
    (e5,e4),(e4,e6),(e4,e5),(e4,e4),(e4,e3),(e4,e2),(e4,e1),(e3,e6),(e3,e4),
    (e3,e3),(e2,e4),(e1,e4)] false)),
  (98,relation "hbf!172" (bit false)),
  (101,relation "psc_f!168" (bit false)),
  (108,relation "fr!175" (cases2 [(e3,e5)] true)),
  (110,relation "rs_prime!181" (bit false)),
  (111,relation "eco!174" (cases2 [(e0,e1),(e0,e2),(e1,e2),(e0,e3),(e1,e3),
    (e2,e3),(e2,e5),(e0,e5),(e1,e5),(e3,e5),(e0,e6),(e1,e6),(e3,e6),(e2,e6),(e5,e6)] true)),
  (113,relation "sw_prime!179" (bit false)),
  (116,relation "hb!177" (cases2 [(e0,e5),(e1,e5),(e2,e5),(e3,e5),(e5,e6),
    (e3,e6),(e2,e6),(e2,e3),(e1,e6),(e1,e3),(e1,e2),(e0,e6),(e0,e3),(e0,e2),(e0,e1)] true)),
  (118,relation "sw!178" (bit false)),
  (120,relation "fhb!173" (bit false)),
  (121,relation "rfstar!182" (cases2 [(e6,e6),(e5,e6),(e5,e5),(e3,e3),
    (e2,e3),(e2,e2),(e1,e1),(e0,e0)] true)),
  (122,relation "hb!145" (cases2 [(e0,e1),(e0,e2),(e0,e3),(e0,e6),(e1,e2),
    (e1,e3),(e1,e6),(e2,e3),(e2,e6),(e3,e6),(e5,e6),(e3,e5),(e2,e5),(e1,e5),(e0,e5)] true)),
  (124,relation "race!165" (bit false)),
  (125,relation "scb!170" (cases2 [(e5,e6),(e3,e6),(e3,e5),(e2,e6),(e2,e5),
    (e2,e3),(e1,e6),(e1,e5),(e1,e3),(e1,e2),(e0,e6),(e0,e5),(e0,e3),(e0,e2),(e0,e1)] true)),
  (127,relation "rs!180" (bit false)),
  (128,relation "mo!176" (cases2 [(e2,e5),(e1,e5),(e0,e5),(e1,e2),(e0,e2),(e0,e1)] true)),
  (130,relation "sb_neq_loc!171" (bit false)),
  (136,relation "psc_base!169" (bit false))]

/-- Structural insertion keeps every occurrence. Strict ordering is
checked separately so a duplicate position cannot disappear. -/
def insertRow (d : Nat × SE) : Rows → Rows
  | [] => [d]
  | x :: xs => if d.1 ≤ x.1 then d :: x :: xs else x :: insertRow d xs

def bodies := additional.foldr insertRow display
def extended := (interpret bodies).getD []

def conj := app "and"
def disj := app "or"
def deny := un "not"
def sb := bin "sb!183"
def hb := bin "hb!177"
def mo := bin "mo!176"
def fr := bin "fr!175"
def sbDiff := bin "sb_neq_loc!171"

def names := [a1,a2,.atom "a!3",.atom "a!4",.atom "a!5",.atom "a!6",.atom "a!7"]
def a8 := SE.atom "a!8"
def domain := events.map ev

def bind7 (xs : List SE) (body : SE) :=
  bin "let" (.list (names.zipWith (fun n x => SE.list [n,x]) xs)) body

def bind8 (xs : List SE) (x body : SE) :=
  bind7 xs (bin "let" (.list [.list [a8,x]]) body)

def guarded (x y p : SE) := conj [p,active x,active y]

def across (f g : SE → SE → SE) (x y : SE) :=
  disj (domain.map fun z => conj [active z,f x z,g z y])

def matrix (start : Nat) (f : SE → SE → SE) :=
  atSlots start (grid.map fun (i,j) => f (ev i) (ev j))

def pscBase := matrix 927 fun x y =>
  let rhs := domain.map fun z => across (bin "scb!170")
    (fun w v => disj [bit false,bin "hbf!172" w v]) z y
  let outer := domain.zipWith (fun z n =>
    conj [active z,disj [bit false,bin "fhb!173" x z],n]) names
  bind8 rhs (disj outer) (eqn (bin "psc_base!169" x y) (guarded x y a8))

def scb := matrix 976 fun x y =>
  let rhs := domain.map fun z => conj [active z,sbDiff x z,across hb sbDiff z y]
  let p := disj ([sb x y] ++ names ++ [conj [hb x y,loc x y],mo x y,fr x y])
  bind8 rhs (guarded x y p) (eqn (bin "scb!170" x y) a8)

def constraints :=
  let cycle := fun f g => domain.map fun x =>
    bind1 (conj [active x,across f g x x]) (deny a1)
  let eco := bin "eco!174"
  atSlots 710 (cycle fr mo ++ (domain.map fun x => deny (conj [active x,eco x x])) ++ cycle hb eco)

def race := matrix 731 fun x y =>
  let tid := un "tid!163"
  bind1 (conj [deny (eqn (tid x) (tid y)),bin "conflict!166" x y,
    deny (hb x y),deny (hb y x),deny (bit false),active x,active y])
    (eqn (bin "race!165" x y) a1)

def conflict := atSlots 780 (grid.map fun (i,j) =>
  let x := ev i
  let y := ev j
  let anyWrite := disj [bit (writers.contains i),bit (writers.contains j)]
  eqn (bin "conflict!166" x y) (conj [anyWrite,loc x y,active x,active y]))

def unionGrid (start : Nat) (n f g : String) := matrix start fun x y =>
  eqn (bin n x y) (guarded x y (disj [bin f x y,bin g x y]))

def emptyGrid (start : Nat) (n : String) := matrix start fun x y => eqn (bin n x y) (bit false)

def diffLoc := matrix 1025 fun x y =>
  eqn (sbDiff x y) (conj [sb x y,deny (loc x y),active x,active y])

def role (k : String) (x : SE) :=
  let ty := un "etype!161" x
  disj [eqn ty (.atom k),eqn ty (.atom "RMW")]

def selects (x y : SE) := eqn (un "rf_inv!155" y) x
def rf (x y : SE) := conj [role "Load" y,selects x y]

/-- The printer binds the distinguished RF application first. Its
position in an ascending seven-way disjunction still depends on z. -/
def others (z : SE) := domain.filter (fun t => decide (t ≠ z))

def interleave (z first : SE) :=
  let before := (domain.takeWhile fun t => decide (t ≠ z)).length
  names.tail.take before ++ [first] ++ names.tail.drop before

def eco := matrix 1172 fun x y =>
  let rhs := (x :: others x).map fun z => rf z y
  let via := fun (f : SE → SE → SE) =>
    domain.zipWith (fun z n => conj [active z,f x z,n]) (interleave x a1)
  let p := disj ([a1,mo x y,fr x y] ++ via mo ++ via fr)
  bind8 rhs (guarded x y p) (eqn (bin "eco!174" x y) a8)

/-- Only fr and mo enumerate candidate pairs before the complement.
Inactive E4 is still a writer in this static partition. -/
def grouped (start : Nat) (candidates : List Pair) (rel f : SE → SE → SE) :=
  atSlots start ((candidates.map fun (i,j) => f (ev i) (ev j)) ++
    ((grid.filter (!candidates.contains ·)).map fun (i,j) => eqn (rel (ev i) (ev j)) (bit false)))

def fromRead := grouped 1221 (pairs readers events.reverse) fr fun x y =>
  let rhs := domain.map fun z => conj [active z,role "Load" x,selects z x,mo z y]
  bind7 rhs (eqn (fr x y) (conj [disj names,deny (eqn x y),active x,active y]))

def modification := grouped 1270 (pairs writers writers) mo fun x y =>
  bind1 (conj [bin "<" (co x) (co y),role "Store" x,role "Store" y,loc x y,active x,active y])
    (eqn (mo x y) a1)

def happensBefore := matrix 1319 fun x y =>
  let step := fun i j => disj [sb i j,bin "sw!178" i j]
  let path := domain.map fun z => conj [active z,step x z,hb z y]
  bind1 (disj (step x y :: path)) (eqn (hb x y) (guarded x y a1))

def releaseSeq := matrix 1466 fun x y =>
  let p := across (bin "rs_prime!181") (bin "rfstar!182") x y
  bind1 (guarded x y p) (eqn (bin "rs!180" x y) a1)

def rfStar := matrix 1564 fun x y =>
  let star := bin "rfstar!182"
  let via := (others y).map fun z => conj [active z,role "Load" z,selects x z,star z y]
  let direct := conj [active y,a1,star y y]
  let p := disj (a1 :: eqn x y :: interleave y direct)
  bind8 (rf x y :: via) (guarded x y p) (eqn (star x y) a8)

/-- The printer includes initial-to-noninitial edges separately from PO,
even for the inactive target. -/
def sequenced := atSlots 1613 (grid.map fun (i,j) =>
  let x := ev i
  let y := ev j
  eqn (sb x y) (guarded x y (disj [bin "po!152" x y,bit (i == e0 && j != e0)])))

def bridge := matrix 1662 fun x y => eqn (bin "hb!145" x y) (guarded x y (hb x y))

def first := [constraints,race,conflict,unionGrid 829 "psc!167" "psc_base!169" "psc_f!168",
  emptyGrid 878 "psc_f!168"].flatten
def middle := [diffLoc,emptyGrid 1074 "hbf!172",emptyGrid 1123 "fhb!173",eco,fromRead,
  modification].flatten
def finalGrids := [happensBefore,unionGrid 1368 "sw!178" "sw_prime!179" "asw!151",
  emptyGrid 1417 "sw_prime!179",releaseSeq,emptyGrid 1515 "rs_prime!181",rfStar,sequenced,
  bridge].flatten

def bulk := first ++ pscBase ++ scb ++ middle ++ finalGrids
def combined := roots.take 522 ++ bulk ++ roots.drop 522
def selected := List.range' 179 245 ++ List.range' 426 81 ++ List.range' 514 1200
def remaining := List.range 179 ++ List.range' 424 2 ++ List.range' 507 7

/-- Conservative extension. The numeral fallback in atom must remain
available even when a new global name appears. -/
structure Extends (old new : Table) : Prop where
  lookup : ∀ n f, old.lookup n = some f → new.lookup n = some f
  numeralFree : ∀ n, (numeral (.atom n)).isSome → new.lookup n = none

def link (ins gen defs : List SE) : Option Tape :=
  if matchesRows (defs[·]?) additional && matchesRows (ins[·]?) bulk then
    Packet.attach ins gen defs
  else none

structure Linked (ins gen defs : List SE) (t : Tape) : Prop where
  earlier : Accepted ins gen defs t
  model : Attached (defs[·]?) bodies
  installed : Attached (ins[·]?) combined
  generic : Attached (fun i => gen[i-179]?) bulk
  truth : ∀ i ∈ selected, ∃ r, ins[i]? = some r ∧ TrueAt extended chosen r

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations
