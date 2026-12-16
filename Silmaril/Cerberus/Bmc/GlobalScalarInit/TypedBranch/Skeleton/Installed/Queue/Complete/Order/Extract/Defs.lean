module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
open Packet Relations Event Silmaril.Logic.Smt

/-- Open typed bodies. The small table is used for symbolic resolution
only. An admissible full table must preserve each of these lookups. -/
structure Bodies where
  active : Term .bool
  kind : Term .kind
  inv : Term .event
  mo : Term .bool
  fr : Term .bool
  eco : Term .bool
  sb : Term .bool
  sw : Term .bool
  hb : Term .bool
  loc : Term .bool
  po : Term .bool
  clock : Term .int
  tid : Term .int
  addr : Term .addr
  rval : Term .payload
  wval : Term .payload
  ptr3 : Term .ptr
  ptr6 : Term .ptr
  lower : Term .int
  upper : Term .int

def Bodies.table (s : Bodies) : Table := [
  ("guard!162",⟨.one,⟨.bool,s.active⟩⟩),
  ("etype!161",⟨.one,⟨.kind,s.kind⟩⟩),
  ("rf_inv!155",⟨.one,⟨.event,s.inv⟩⟩),
  ("mo!176",⟨.two,⟨.bool,s.mo⟩⟩),
  ("fr!175",⟨.two,⟨.bool,s.fr⟩⟩),
  ("eco!174",⟨.two,⟨.bool,s.eco⟩⟩),
  ("sb!183",⟨.two,⟨.bool,s.sb⟩⟩),
  ("sw!178",⟨.two,⟨.bool,s.sw⟩⟩),
  ("hb!177",⟨.two,⟨.bool,s.hb⟩⟩),
  ("same_loc!154",⟨.two,⟨.bool,s.loc⟩⟩),
  ("po!152",⟨.two,⟨.bool,s.po⟩⟩),
  ("co_clk!153",⟨.one,⟨.int,s.clock⟩⟩),
  ("tid!163",⟨.one,⟨.int,s.tid⟩⟩),
  ("addr!159",⟨.one,⟨.addr,s.addr⟩⟩),
  ("rval!157",⟨.one,⟨.payload,s.rval⟩⟩),
  ("wval!156",⟨.one,⟨.payload,s.wval⟩⟩),
  ("_501_518!79",⟨.zero,⟨.ptr,s.ptr3⟩⟩),
  ("_506_570!131",⟨.zero,⟨.ptr,s.ptr6⟩⟩),
  ("|ivmin(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!8|",⟨.zero,⟨.int,s.lower⟩⟩),
  ("|ivmax(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!24|",⟨.zero,⟨.int,s.upper⟩⟩)]

mutual
/-- All spellings in a tree, including binders and operators. -/
def atoms : SE → List String
  | .atom n => [n]
  | .list xs => atomsList xs

def atomsList : List SE → List String
  | [] => []
  | x :: xs => atoms x ++ atomsList xs
end

def rfNames := (inverse.flatMap fun r => atoms r.2).eraseDups

/-- Signature only. Preserve all 20 bindings and their typed bodies.
For overloaded resolution also exclude extra lookups anywhere in
the two RF trees, even in unsuccessful alternatives. -/
structure Admits (s : Bodies) (fs : Table) : Prop where
  inventory : inventoryOK fs = true
  bindings : s.table.map (fun p => fs.lookup p.1) = s.table.map (fun p => some p.2)
  scope : rfNames.map (fun n => fs.lookup n) = rfNames.map (fun n => s.table.lookup n)

def tids := (fields.drop 7).take 7
def roles := (fields.drop 21).take 7
def diagonals := constraints.drop 14

/-- In installed order. Include the explicit false complements. -/
def families : List Rows := [inverse,coherence,tids,roles,diagonals,eco,
  fromRead,modification,happensBefore,sequenced]

def slots := List.range' 424 34 ++ List.range' 465 7 ++ List.range' 479 7 ++
  List.range' 724 7 ++ List.range' 1172 196 ++ List.range' 1613 49

def select (rs : Rows) : Rows :=
  let cut := fun i k => (rs.drop i).take k
  cut 424 34 ++ cut 465 7 ++ cut 479 7 ++ cut 724 7 ++ cut 1172 196 ++ cut 1613 49

/-- Exact occurrence labels and complete trees before let substitution.
Only the selected rows need satisfy the interpretation. -/
def attachedOrder (rs : Rows) : Bool :=
  decide (rs.map Prod.fst = List.range 1714 ∧ select rs = families.flatten)

/-- Exact signed int bounds from the prelude, in installed order. -/
def signedLimits : Rows := [(2,eqn lo (neg "2147483648")),(18,eqn hi (.atom "2147483647"))]

def selectLimits (rs : Rows) : Rows := (rs.drop 2).take 1 ++ (rs.drop 18).take 1
def selectValues (rs : Rows) := selectLimits rs ++ select rs

def attachedValues (rs : Rows) : Bool :=
  attachedOrder rs && decide (selectLimits rs = signedLimits)

/-- What the RF payload conjunct says about two projected base integers.
A specified writer forces exact equality even outside the limits. -/
def ScalarAgreement (lower upper : Int) (read : Loaded Int) : Loaded Int → Prop
  | .specified n => read = .specified n
  | .unspecified _ => ∃ n, read = .specified n ∧ lower ≤ n ∧ n ≤ upper

/-- Ten more definitions, with arbitrary bodies of the required sorts. -/
structure SiteBodies where
  asw : Term .bool
  high : Term .addr
  origin : Term .addr
  branch : Term .bool
  ptr1 : Term .ptr
  ptr2 : Term .ptr
  ptr4 : Term .ptr
  ptr5 : Term .ptr
  arg4 : Term .lint
  arg5 : Term .lint

def SiteBodies.table (d : SiteBodies) : Table := [
  ("asw!151",⟨.two,⟨.bool,d.asw⟩⟩),
  ("addr_max!158",⟨.one,⟨.addr,d.high⟩⟩),
  ("base_addr_1!138",⟨.zero,⟨.addr,d.origin⟩⟩),
  ("_488_545!106",⟨.zero,⟨.bool,d.branch⟩⟩),
  ("_509_511!72",⟨.zero,⟨.ptr,d.ptr1⟩⟩),
  ("?_483!71",⟨.zero,⟨.ptr,d.ptr2⟩⟩),
  ("_502_546!107",⟨.zero,⟨.ptr,d.ptr4⟩⟩),
  ("_504_558!119",⟨.zero,⟨.ptr,d.ptr5⟩⟩),
  ("_503_547!108",⟨.zero,⟨.lint,d.arg4⟩⟩),
  ("_505_559!120",⟨.zero,⟨.lint,d.arg5⟩⟩)]

structure ProfileAdmits (s : Bodies) (d : SiteBodies) (fs : Table) : Prop where
  order : Admits s fs
  sites : d.table.map (fun p => fs.lookup p.1) = d.table.map (fun p => some p.2)

def pointerLinks : Rows := [
  (99,eqn (pointer e6) (pointer e2)),
  (115,disj [flag,conj [eqn (pointer e5) (pointer e2),eqn noArg (spec "31")]]),
  (130,disj [deny flag,conj [eqn (pointer e4) (pointer e2),eqn yesArg (spec "23")]]),
  (156,eqn (pointer e3) (pointer e2)),
  (173,eqn (pointer e1) (pointer e0)),
  (174,eqn (pointer e2) (pointer e1))]

def orders := dependencies.drop 147
def guards := (fields.drop 14).take 7
def spans := (fields.drop 28).take 14
def siteFamilies := [pointerLinks,orders,tids,guards,roles,spans,locations]

def selectLinks (rs : Rows) : Rows :=
  let cut := fun i k => (rs.drop i).take k
  cut 99 1 ++ cut 115 1 ++ cut 130 1 ++ cut 156 1 ++ cut 173 2

/-- Standalone structural support, sharing the 14 static partition
rows with the order equations. -/
def selectSites (rs : Rows) : Rows :=
  let cut := fun i k => (rs.drop i).take k
  selectLinks rs ++ cut 326 98 ++ cut 465 7 ++ cut 472 7 ++ cut 479 7 ++
    cut 486 14 ++ cut 514 49

def attachedSites (rs : Rows) : Bool :=
  decide (rs.map Prod.fst = List.range 1714 ∧ selectSites rs = siteFamilies.flatten)

/-- Interleave the supports in installed order, counting the shared
partition once. Neither attachment check evaluates an assertion. -/
def selectProfile (rs : Rows) : Rows :=
  let cut := fun i k => (rs.drop i).take k
  selectLimits rs ++ selectLinks rs ++ cut 326 98 ++ cut 424 34 ++ cut 465 7 ++
    cut 472 7 ++ cut 479 7 ++ cut 486 14 ++ cut 514 49 ++ cut 724 7 ++
    cut 1172 196 ++ cut 1613 49

def profileSlots := [2,18,99,115,130,156,173,174] ++ List.range' 326 132 ++
  List.range' 465 35 ++ List.range' 514 49 ++ List.range' 724 7 ++
  List.range' 1172 196 ++ List.range' 1613 49

def attachedProfile (rs : Rows) := attachedValues rs && attachedSites rs

def sitePointer (s : Bodies) (d : SiteBodies) : Event → Term .ptr
  | e0 => .ptr (.lit 1) (.call₀ d.origin)
  | e1 => .call₀ d.ptr1
  | e2 => .call₀ d.ptr2
  | e3 => .call₀ s.ptr3
  | e4 => .call₀ d.ptr4
  | e5 => .call₀ d.ptr5
  | e6 => .call₀ s.ptr6

def mask (b : Bool) : Event → Bool
  | e4 => b
  | e5 => !b
  | _ => true

/-- The active allocation and inclusive endpoints, before the View
forgets addresses. The disabled pointer may have a different span. -/
def Geometry (s : Bodies) (d : SiteBodies) (c : Extension) (u : View) : Prop :=
  let b := d.branch.eval c e0 e0
  let a := d.origin.eval c e0 e0
  ∀ i, u.fixed.active i = mask b (symbol i) ∧
    (u.fixed.active i = true →
      (sitePointer s d (symbol i)).eval c e0 e0 = .allocated 1 a ∧
      s.addr.eval c (symbol i) e0 = a ∧ d.high.eval c (symbol i) e0 = ⟨a.index + 3⟩)

/-- The two adjustment candidates are resolved even if the input fits.
Each field is an open body of a nullary definition. -/
structure Conversion where
  n : Term .int
  du : Term .int
  ru : Term .int
  ds : Term .int
  rs : Term .int

structure OperandBodies where
  first : Term .lint
  last : Term .lint
  init : Term .lint
  unsigned : Term .bool
  start : Conversion
  yes : Conversion
  no : Conversion

def Conversion.named (v : Conversion) (name : String) (d : Nat) : Table :=
  let entry := fun (stem : String) (j : Nat) (x : Term .int) =>
    (stem ++ "_" ++ decimal 3 j ++ "!" ++ decimal 3 (j-439),
      (⟨.zero,⟨.int,x⟩⟩ : Binding))
  [(name,⟨.zero,⟨.int,v.n⟩⟩),entry "dlt_395" d v.du,entry "r_396" (d+1) v.ru,
    entry "dlt_395" (d+2) v.ds,entry "r_396" (d+3) v.rs]

def Conversion.table (v : Conversion) (k : Nat) : Table :=
  v.named ("n_457_" ++ decimal 3 k ++ "!" ++ decimal 3 (k-439)) (k+1)

def OperandBodies.table (v : OperandBodies) : Table := [
  ("load__501_518!139",⟨.zero,⟨.lint,v.first⟩⟩),
  ("load__506_570!142",⟨.zero,⟨.lint,v.last⟩⟩),
  ("_510_512!73",⟨.zero,⟨.lint,v.init⟩⟩),
  ("|is_unsigned(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!56|",⟨.zero,⟨.bool,v.unsigned⟩⟩)]
  ++ v.start.table 513 ++ v.yes.table 548 ++ v.no.table 560

def fetchRows : Rows :=
  let get := fun x k => conj [specified x,fetch (nVar k) x]
  [(113,disj [flag,get noArg 560,deny (specified noArg)]),
   (128,disj [deny flag,get yesArg 548,deny (specified yesArg)]),
   (168,disj [deny (specified initArg),get initArg 513]),
   (170,eqn initArg (spec "17"))]

def operandRows := fetchRows ++ payloads
def operandNames := (operandRows.flatMap fun r => atoms r.2).eraseDups

def operandTable (s : Bodies) (d : SiteBodies) (v : OperandBodies) :=
  v.table ++ d.table ++ s.table

/-- Preserve the typed bindings and every negative lookup relevant
to resolution, including the unused alternatives of get_Int. -/
structure OperandAdmits (s : Bodies) (d : SiteBodies) (v : OperandBodies) (fs : Table) : Prop where
  profile : ProfileAdmits s d fs
  bindings : v.table.map (fun p => fs.lookup p.1) = v.table.map (fun p => some p.2)
  scope : operandNames.all (fun n =>
    ((operandTable s d v).lookup n).isSome || (fs.lookup n).isNone) = true

def operandCuts (rs : Rows) : Rows :=
  let cut := fun i k => (rs.drop i).take k
  cut 113 1 ++ cut 128 1 ++ cut 168 1 ++ cut 170 1 ++ cut 507 7

def attachedOperands (rs : Rows) := attachedProfile rs && decide (operandCuts rs = operandRows)

def selectOperands (rs : Rows) : Rows :=
  let cut := fun i k => (rs.drop i).take k
  (selectLimits rs ++ cut 99 1 ++ cut 113 1 ++ cut 115 1 ++ cut 128 1) ++
    (cut 130 1 ++ cut 156 1 ++ cut 168 1 ++ cut 170 1 ++ cut 173 2) ++
    (cut 326 98 ++ cut 424 34 ++ cut 465 7 ++ cut 472 7 ++ cut 479 7) ++
    (cut 486 14 ++ cut 507 7 ++ cut 514 49 ++ cut 724 7 ++ cut 1172 196 ++ cut 1613 49)

def operandSlots := [2,18,99,113,115,128,130,156,168,170,173,174] ++ List.range' 326 132 ++
  List.range' 465 35 ++ List.range' 507 56 ++ List.range' 724 7 ++
  List.range' 1172 196 ++ List.range' 1613 49

def unspecifiedInt : Term .lint :=
  .unary .unspecified (.unary .basic (.unary .integer (.unary .signed (.lit .int))))

/-- Integer subterm shared by comparison and store conversions. -/
def Conversion.narrow (k : Conversion) (s : Bodies) (unsigned : Term .bool) : Term .int :=
  let n := Term.call₀ k.n
  let hi := Term.call₀ s.upper
  let step := fun r d => Term.ite (.le (.call₀ r) hi) (.call₀ r)
    (.add (.call₀ r) (.mul (.minus (.lit 1)) (.call₀ d)))
  let adjust := Term.ite (.call₀ unsigned) (step k.ru k.du) (step k.rs k.ds)
  let fits := Term.conj (.le (.call₀ s.lower) n) (.le n hi)
  .ite fits n adjust

/-- The typed right hand side of converted, after simultaneous let
substitution. Argument specifiedness and range of n are separate tests. -/
def Conversion.term (k : Conversion) (s : Bodies) (unsigned : Term .bool)
    (arg : Term .lint) : Term .lint :=
  .ite (.unary .specifiedInt (.call₀ arg))
    (.unary .specified (k.narrow s unsigned)) unspecifiedInt

/-- All seven installed equalities hold even at a disabled store.
The two arm arguments are connected to literals only when enabled. -/
structure PayloadEquations (s : Bodies) (d : SiteBodies) (v : OperandBodies)
    (c : Extension) (u : View) : Prop where
  first : (u.row 3).payload = v.first.eval c e0 e0
  last : (u.row 6).payload = v.last.eval c e0 e0
  create : (u.row 0).payload = .unspecified signedInt
  init : (u.row 1).payload = (v.start.term s v.unsigned v.init).eval c e0 e0
  store : (u.row 2).payload = .specified 18
  yes : (u.row 4).payload = (v.yes.term s v.unsigned d.arg4).eval c e0 e0
  no : (u.row 5).payload = (v.no.term s v.unsigned d.arg5).eval c e0 e0

/-- b is the interpreted flag. No equation here determines its value. -/
structure ReaderValues (u : View) (b : Bool) : Prop where
  active : ∀ i, u.fixed.active i = mask b (symbol i)
  init : (u.row 1).payload = .specified 17
  yes : b = true → (u.row 4).payload = .specified 23
  no : b = false → (u.row 5).payload = .specified 31
  guardSource : u.choices.rf 3 = 2
  reloadSource : u.choices.rf 6 = (if b then 4 else 5)
  guardRead : (u.row 3).payload = .specified 18
  reload : (u.row 6).payload = .specified (if b then 23 else 31)

/-- A comparison has two Loaded_Int arguments and two independent
integer fetches, each with its own two possible adjustments. -/
structure CompareBodies where
  x : Term .lint
  y : Term .lint
  left : Conversion
  right : Conversion

structure DecisionBodies where
  inner : CompareBodies
  outer : CompareBodies
  tested : Term .lint
  number : Term .int
  seq1 : Term .bool

def CompareBodies.table (p : CompareBodies) (x y a b : String) (d : Nat) : Table :=
  [(x,⟨.zero,⟨.lint,p.x⟩⟩),(y,⟨.zero,⟨.lint,p.y⟩⟩)] ++
    p.left.named a d ++ p.right.named b (d+4)

def DecisionBodies.table (w : DecisionBodies) : Table :=
  [("_489_543!104",⟨.zero,⟨.lint,w.tested⟩⟩),("_490_544!105",⟨.zero,⟨.int,w.number⟩⟩),
   ("seq_1!141",⟨.zero,⟨.bool,w.seq1⟩⟩)] ++
  w.inner.table "_496_519!80" "_497_520!81" "_498_521!82" "_499_522!83" 523 ++
  w.outer.table "_491_531!92" "_492_532!93" "_493_533!94" "_494_534!95" 535

/-- Select the same complete trees from the installed queue (base 0)
and the original comparison templates (base 132). -/
def decisionCuts (rs : Rows) (base : Nat := 0) : Rows :=
  let cut := fun i k => (rs.drop (i-base)).take k
  cut 134 2 ++ cut 145 1 ++ cut 155 1 ++ cut 157 3

def decisionRows := decisionCuts comparisons 132
def decisionNames := (decisionRows.flatMap fun r => atoms r.2).eraseDups

def decisionTable (s : Bodies) (d : SiteBodies) (v : OperandBodies) (w : DecisionBodies) :=
  w.table ++ operandTable s d v

/-- Additional bindings and absent lookups only. Neither the flag nor
the numeric results are constrained by this signature. -/
structure DecisionAdmits (s : Bodies) (d : SiteBodies) (v : OperandBodies)
    (w : DecisionBodies) (fs : Table) : Prop where
  operands : OperandAdmits s d v fs
  bindings : w.table.map (fun p => fs.lookup p.1) = w.table.map (fun p => some p.2)
  scope : decisionNames.all (fun n =>
    ((decisionTable s d v w).lookup n).isSome || (fs.lookup n).isNone) = true

def attachedDecision (rs : Rows) := attachedOperands rs && decide (decisionCuts rs = decisionRows)

/-- Interleave optional final conversion rows without duplicating the decision support. -/
def decisionWith (rs fetchRow copyRow resultRow : Rows) : Rows :=
  let cut := fun i k => (rs.drop i).take k
  (selectLimits rs ++ fetchRow ++ cut 99 1 ++ copyRow ++ cut 113 1 ++ cut 115 1 ++ cut 128 1) ++
    (cut 130 1 ++ cut 134 2 ++ cut 145 1 ++ cut 155 1 ++ cut 156 1 ++ cut 157 3) ++
    (cut 168 1 ++ cut 170 1 ++ cut 173 2 ++ resultRow ++ cut 326 98 ++ cut 424 34) ++
    (cut 465 7 ++ cut 472 7 ++ cut 479 7 ++ cut 486 14 ++ cut 507 7) ++
    (cut 514 49 ++ cut 724 7 ++ cut 1172 196 ++ cut 1613 49)

def selectDecision (rs : Rows) := decisionWith rs [] [] []

def decisionSlotsWith (fetchSlot copySlot resultSlot : List Nat) :=
  [2,18] ++ fetchSlot ++ [99] ++ copySlot ++ [113,115,128,130,134,135,145] ++
  List.range' 155 5 ++ [168,170,173,174] ++ resultSlot ++ List.range' 326 132 ++ List.range' 465 35 ++ List.range' 507 56 ++
  List.range' 724 7 ++ List.range' 1172 196 ++ List.range' 1613 49

def decisionSlots := decisionSlotsWith [] [] []

/-- Model-side observations before return conversion. ReaderValues
also identifies the active arm, selected writers and projected payloads. -/
structure Decided (d : SiteBodies) (v : OperandBodies) (w : DecisionBodies)
    (c : Extension) (u : View) : Prop where
  first : v.first.eval c e0 e0 = .specified 18
  comparison : w.outer.x.eval c e0 e0 = .specified 0
  tested : w.tested.eval c e0 e0 = .specified 1
  number : w.number.eval c e0 e0 = 1
  flag : d.branch.eval c e0 e0 = false
  reads : ReaderValues u false
  last : v.last.eval c e0 e0 = .specified 31

/-- The last load already belongs to OperandBodies. Only the two new
Loaded_Int bindings and the five Int bindings are added here. -/
structure ReturnBodies where
  arg : Term .lint
  conv : Conversion
  result : Term .lint

def ReturnBodies.table (b : ReturnBodies) : Table := [
  ("_507_571!132",⟨.zero,⟨.lint,b.arg⟩⟩),
  (resultName,⟨.zero,⟨.lint,b.result⟩⟩)] ++ b.conv.table 572

def returnTable (s : Bodies) (d : SiteBodies) (v : OperandBodies) (w : DecisionBodies)
    (b : ReturnBodies) := b.table ++ decisionTable s d v w

def returnCuts (rs : Rows) : Rows :=
  (rs.drop 98).take 1 ++ (rs.drop 100).take 1 ++ (rs.drop 176).take 1

def returnRows : Rows :=
  [(98,disj [deny (specified finalArg),conj [specified finalArg,fetch (nVar 572) finalArg]]),
   (100,eqn finalArg lastLoad),
   (176,converted finalArg 572 (eqn (.atom resultName)))]

def returnNames := (returnRows.flatMap fun r => atoms r.2).eraseDups

/-- Preserve lookup successes and failures for full resolution, including
both alternatives of get_Int and both unused adjustment branches. -/
structure ReturnAdmits (s : Bodies) (d : SiteBodies) (v : OperandBodies) (w : DecisionBodies)
    (b : ReturnBodies) (fs : Table) : Prop where
  decision : DecisionAdmits s d v w fs
  bindings : b.table.map (fun p => fs.lookup p.1) = b.table.map (fun p => some p.2)
  scope : returnNames.all (fun n =>
    ((returnTable s d v w b).lookup n).isSome || (fs.lookup n).isNone) = true

def attachedReturn (rs : Rows) := attachedDecision rs && decide (returnCuts rs = returnRows)
def selectReturn (rs : Rows) :=
  decisionWith rs ((rs.drop 98).take 1) ((rs.drop 100).take 1) ((rs.drop 176).take 1)
def returnSlots := decisionSlotsWith [98] [100] [176]

/-- The binding and the public typed lookup denote the same selected
reload. This is an installed model observation, with no Core stack claim. -/
structure Returned (v : OperandBodies) (b : ReturnBodies) (fs : Table) (c : Extension) : Prop where
  copy : b.arg.eval c e0 e0 = v.last.eval c e0 e0
  number : b.conv.n.eval c e0 e0 = 31
  binding : b.result.eval c e0 e0 = v.last.eval c e0 e0
  lookup : value fs c .lint (.atom resultName) = some (.specified 31)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
