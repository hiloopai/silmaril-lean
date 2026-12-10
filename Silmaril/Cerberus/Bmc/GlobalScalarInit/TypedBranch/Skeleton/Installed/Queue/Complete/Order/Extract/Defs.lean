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

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract
