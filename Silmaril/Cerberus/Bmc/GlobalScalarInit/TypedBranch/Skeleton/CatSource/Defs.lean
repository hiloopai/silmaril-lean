module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs

/-! Selected exact queued RC11 equations for source elimination on the pinned branch. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource

open Silmaril.Logic.Smt GuardBinding
open GuardBinding.Semantics.Decision (wireName)
open MemoryAssertions (AstSort)
open ExactRf (Tree app ua ctor eq andT orT event eventType guard etype source)

structure Entry where
  key : String
  fromAid : Nat
  toAid : Nat
  slots : Option (Nat × Nat)
  term : Nat
  deriving BEq

structure Capture where
  /-- The full Common RF prefix uses the same declaration and term table.
  New CAT trees extend, rather than re-number, those tables. -/
  rf : ExactRf.Capture
  entries : List Entry

def entryOf : SE → Option Entry
  | .list [.atom k,a,b,t] => do return ⟨k,← natural a,← natural b,none,← natural t⟩
  | .list [.atom k,a,b,g,q,t] => do return ⟨k,← natural a,← natural b,some (← natural g,← natural q),← natural t⟩
  | _ => none

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128*1024 then none else
    let some [.list [.atom "cat-source-v1",
      .list [.atom "stage", .atom "generic-cat-after-construction-before-solver-add"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "function-key", fn], .list (.atom "queue" :: q), .list [.atom "rows", .list rs],
      .list [.atom "groups", .list gs], .list [.atom "inventory", si, di, .list ci],
      .list [.atom "cat", .list es], .list [.atom "sorts", .list ss],
      .list [.atom "decls", .list ds], .list [.atom "terms", .list ts]]] :=
      readForms input.toUTF8.data.toList | none
    let a ← MemoryAssertions.decodePayload fn q rs gs ss ds ts
    let rf : ExactRf.Capture := ⟨a, ← natural si, ← natural di, ← ci.mapM natural⟩
    return ⟨rf, ← es.mapM entryOf⟩

def Entry.ends (e : Entry) := (e.key,e.fromAid,e.toAid)

def Capture.find (c : Capture) (k : String) (a b : Nat) : Option Entry :=
  c.entries.find? (fun e => e.ends == (k,a,b))

abbrev Pair := Nat × Nat

def seqPairs : List Pair := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,5),(4,5)]
def hbPairs : List Pair := [(1,2),(1,3),(1,4),(3,5),(4,5)]
def frPairs : List Pair := [(2,1),(5,3),(5,4)]
def ecoPairs : List Pair := frPairs ++ [(3,1),(4,1)]
def moPairs : List Pair := [(0,1),(0,3),(0,4),(1,3),(1,4),(3,1),(4,1)]
def rfPairs : List Pair := [(0,2),(0,5),(1,2),(1,5),(3,2),(3,5),(4,2),(4,5)]
def forwardClockPairs : List Pair := [(2,3),(2,4),(3,2),(4,2)]
def clockApartPairs : List Pair := [(1,3),(1,4)]
def coherencePairs : List Pair := [(1,1),(3,3),(4,4)]

def keys : List (String × List Pair) := [
  ("po",seqPairs),("sb",seqPairs),("hb",hbPairs),("hb-export",hbPairs),
  ("fr",frPairs),("eco",ecoPairs),("mo",moPairs),("co-map",moPairs),("rf-map",rfPairs),
  ("sb_rf",forwardClockPairs),("coh",coherencePairs),("apart",clockApartPairs),
  ("clock",(List.range 6).map (fun i => (i,i)))]

def isMap (k : String) := k == "rf-map" || k == "co-map"
def isCommon (k : String) := k == "po" || k == "apart" || k == "clock"

def ev (i : Nat) := ctor event (PointerSupport.eventName i)
def rel (name : String) (a b : Nat) := ua .bool name [ev a,ev b]
def clock (name : String) (i : Nat) := ua .int name [ev i]
def act (i : Nat) := guard (ev i)
def bool : Bool → Tree
  | true => app .bool "true" "true" []
  | false => app .bool "false" "false" []
def notT (p : Tree) := app .bool "not" "not" [p]
def implies (x y : Tree) := app .bool "implies" "=>" [x,y]
def lt (x y : Tree) := app .bool "lt" "<" [x,y]

def typeTest (name : String) (i : Nat) := eq (etype (ev i)) (ctor eventType name)
def memoryKind (name : String) (i : Nat) := orT [typeTest name i,typeTest "RMW" i]

def rfMap (a b : Nat) := andT [memoryKind "Load" b,eq (source (ev b)) (ev a)]
def loc := rel "same_loc!154"
def coClk := clock "co_clk!153"
def coMap (a b : Nat) := andT [lt (coClk a) (coClk b),memoryKind "Store" a,memoryKind "Store" b,loc a b]
def po := rel "po!152"
def sb := rel "sb!183"
def hb := rel "hb!177"
def sw := rel "sw!178"
def hbExport := rel "hb!145"
def mo := rel "mo!176"
def fr := rel "fr!175"
def eco := rel "eco!174"
def sbRfClk := clock "sb_rf!184"

def gated (a b : Nat) (x : Tree) := andT [x,act a,act b]
def union (x y : Tree) := orT [x,y]

/-- Actual GenericModel composition: guard every intermediate and retain every
summand, including those that cannot contribute to a particular proof. -/
def compose (f g : Nat → Nat → Tree) (a b : Nat) :=
  orT ((List.range 6).map fun j => andT [act j, f a j, g j b])

def isZero (a : MemoryAssertions.Capture) (j : Nat) : Bool :=
  match a.terms[j]? with
  | some (.int z) => z == 0
  | _ => false

def zeroRef (a : MemoryAssertions.Capture) : Option Tree := do
  let j ← (List.range a.terms.size).find? (isZero a)
  return .ref .int j

/-- Mirror the full typed subtrees of the selected, installed assertions.
In particular the CAT `hb` used by `coh` is not the builtin export. -/
def template (m : MemoryAssertions.Capture) (k : String) (a b : Nat) : Option Tree :=
  match k with
  | "po" => some (eq (po a b) (bool true))
  | "sb" => some (eq (sb a b) (gated a b (union (po a b) (bool false))))
  | "hb" =>
    let step := fun x y => union (sb x y) (sw x y)
    some (eq (hb a b) (gated a b (union (step a b) (compose step hb a b))))
  | "hb-export" => some (eq (hbExport a b) (gated a b (hb a b)))
  | "rf-map" => some (rfMap a b)
  | "co-map" => some (coMap a b)
  | "mo" => some (eq (mo a b) (gated a b (coMap a b)))
  | "fr" => some (eq (fr a b) (gated a b (andT [compose (fun x y => rfMap y x) mo a b,notT (eq (ev a) (ev b))])))
  | "eco" => some (eq (eco a b) (gated a b (union (rfMap a b)
      (union (mo a b) (union (fr a b) (union (compose mo rfMap a b) (compose fr rfMap a b)))))))
  | "coh" => some (notT (andT [act a, compose hb eco a b]))
  | "sb_rf" => some (implies (andT [act a,act b,union (sb a b) (rfMap a b)]) (lt (sbRfClk a) (sbRfClk b)))
  | "apart" => some (implies (andT [act a,act b,notT (eq (ev a) (ev b)),loc a b])
      (notT (eq (coClk a) (coClk b))))
  | "clock" => (zeroRef m).map fun z => if a == 0 then eq (coClk a) z else app .bool "gt" ">" [coClk a,z]
  | _ => none

/-- The declaration and term indices of the old wire survive verbatim as a
prefix, including the actual `rf_inv` used by the earlier satisfaction theorem. -/
def commonPrefix (c : Capture) (r : ExactRf.Capture) : Bool :=
  let a := c.rf.ast
  c.rf.eventSort == r.eventSort && c.rf.inverse == r.inverse && c.rf.constructors == r.constructors &&
  {a with sorts := a.sorts.extract 0 r.ast.sorts.size, decls := a.decls.extract 0 r.ast.decls.size,
          terms := a.terms.extract 0 r.ast.terms.size} == r.ast

def checkEntry (c : Capture) (e : Entry) : Bool :=
  let a := c.rf.ast
  (match e.slots with
  | none => isMap e.key
  | some (g,q) => !isMap e.key && g < a.genericCount && (g < a.commonCount) == isCommon e.key &&
    q == a.queuePrefix + g && q < a.queueCount) &&
  (template a e.key e.fromAid e.toAid).any (ExactRf.matchesTree a 40 e.term)

def usedAt (a : MemoryAssertions.Capture) (needle : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, i => i == needle || (a.app i).any fun (_,xs) => xs.any (usedAt a needle n)

/-- The builtin mapping references reoccur in the queued CAT equations, rather
than describing a second relation with merely similar projected edges. -/
def mapsAttached (c : Capture) : Bool := coPairs && rfUses
where
  coPairs := moPairs.all fun (i,j) => ((do
    let x ← c.find "co-map" i j
    let y ← c.find "mo" i j
    let (_, [_,rhs]) ← c.rf.ast.app y.term | none
    let (_, [mapping,_,_]) ← c.rf.ast.app rhs | none
    return mapping == x.term) : Option Bool) == some true
  rfUses := rfPairs.all fun (i,j) => (c.find "rf-map" i j).any fun e =>
    let uses k x y := (c.find k x y).any fun root => usedAt c.rf.ast e.term 40 root.term
    if j == 2 then uses "fr" 2 1 && (if i == 3 || i == 4 then uses "sb_rf" i 2 else true)
    else uses "fr" 5 3 && uses "fr" 5 4

def checkTrees (c : Capture) : Bool :=
  let a := c.rf.ast
  let names := (a.decls.filter (·.op == "uninterpreted")).toList.map (·.name)
  let wanted := keys.flatMap (fun (k,ps) => ps.map (fun (i,j) => (k,i,j)))
  let slots := c.entries.filterMap (fun e => e.slots.map Prod.fst)
  MemoryAssertions.tablesOk a && ExactRf.checkTrees c.rf &&
  names == names.eraseDups && (c.entries.map Entry.ends).isPerm wanted &&
  slots == slots.eraseDups && c.entries.all (checkEntry c) && mapsAttached c

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {r : ExactRf.Capture}

/-- Attach the exact selected CAT roots to the previous RF observation and
its typed carrier. This neither asserts satisfaction nor chooses sources. -/
def check (_ : ExactRf.Linked s m r) (c : Capture) : Bool := commonPrefix c r && checkTrees c

/-- Check the completed, pinned `coh` inventory while retaining every entry
required by the selected source-elimination receipt. The supplemental slots
are checked against the fixed six-action GenericModel interval. This checks
coverage and typed roots, not satisfaction or closure of `hb`. -/
def checkCohCoverage (l : ExactRf.Linked s m r) (c : Capture) : Bool :=
  let supplemental := fun (e : Entry) => e.key == "coh" && [0,2,5].contains e.fromAid
  let slots := c.entries.filterMap (fun e => e.slots.map Prod.fst)
  check l { c with entries := c.entries.filter (fun e => !supplemental e) } &&
  slots == slots.eraseDups && (c.entries.filter (·.key == "coh")).length == 6 &&
  (List.range 6).all fun i => (c.find "coh" i i).any fun e =>
    e.slots == some (408+i,410+i) && checkEntry c e

structure Linked (l : ExactRf.Linked s m r) (c : Capture) : Type where
  checked : check l c = true

def link (l : ExactRf.Linked s m r) (c : Capture) : Option (Linked l c) :=
  if h : check l c then some ⟨h⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource
