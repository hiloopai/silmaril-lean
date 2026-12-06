module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload

open Silmaril.Logic.Smt
open GuardBinding (natural)
open GuardBinding.Semantics.Decision (minName maxName unsignedName)
open MemoryAssertions (AstSort Assertion Row)
open PointerSupport (Pattern datatype vint ua ctor eq notP decision eventTerm producer matchTree)

structure Producer where
  aid : Nat
  slot : Nat
  lhs : Nat
  constructed : Nat
  queued : Nat

structure Capture where
  ast : MemoryAssertions.Capture
  bindCount : Nat
  producers : List Producer

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128 * 1024 then none else
    let some [.list [.atom "write-payload-v1",
      .list [.atom "stage", .atom "generic-cat-after-construction-before-solver-add"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "function-key", fn], .list (.atom "queue" :: q), .list [.atom "rows", .list rs],
      .list [.atom "binds", n, .list ps, .list gs],
      .list [.atom "sorts", .list ss], .list [.atom "decls", .list ds], .list [.atom "terms", .list ts]]] :=
        readForms input.toUTF8.data.toList | none
    let ast ← MemoryAssertions.decodePayload fn q rs gs ss ds ts
    let bs ← ps.mapM fun
      | .list [a,s,l,r,e] => do return ⟨← natural a, ← natural s, ← natural l, ← natural r, ← natural e⟩
      | _ => none
    return ⟨ast, ← natural n, bs⟩

/-- All uninterpreted operand names in a store conversion, other than the
shared signed-int setup declarations. `slots` are the original BindLet slots
for signed remainder/width, unsigned remainder/width, field, and operand. -/
structure Store where
  aid : Nat
  literal : Int
  loaded : String
  integer : String
  unsignedWidth : String
  unsignedRem : String
  signedWidth : String
  signedRem : String
  slots : List Nat

@[expose] def stores : List Store := [
  ⟨1,17,"_510_512!73","n_457_513!74","dlt_395_514!75","r_396_515!76","dlt_395_516!77","r_396_517!78",
    [69,70,71,72,74,76]⟩,
  ⟨3,23,"_503_547!108","n_457_548!109","dlt_395_549!110","r_396_550!111","dlt_395_551!112","r_396_552!113",
    [30,31,32,33,35,37]⟩,
  ⟨4,31,"_505_559!120","n_457_560!121","dlt_395_561!122","r_396_562!123","dlt_395_563!124","r_396_564!125",
    [15,16,17,18,20,22]⟩]

@[expose] def intTy := datatype "IntegerType"
@[expose] def ty := datatype "Ctype"
@[expose] def ctype (i : Pattern) : Pattern :=
  ctor "basic_ty" ty [ctor "integer_bty" (datatype "BasicType") [i]]
@[expose] def signedTy := ctype (ctor "signed_ity" intTy [ctor "int_ibty" (datatype "IntegerBaseType")])
@[expose] def boolTy := ctype (ctor "bool_ity" intTy)
@[expose] def unspec := ctor "unspecified_Int" vint [signedTy]
@[expose] def spec (v : Pattern) := ctor "specified_Int" vint [v]
@[expose] def it (name : String) : Pattern := ua name .int
@[expose] def lo := it minName
@[expose] def hi := it maxName
@[expose] def unsigned := ua unsignedName .bool
@[expose] def andP (a b : Pattern) : Pattern := .app "and" "and" .bool [] [a,b]
@[expose] def orP (args : List Pattern) : Pattern := .app "or" "or" .bool [] args
@[expose] def imp (a b : Pattern) : Pattern := .app "implies" "=>" .bool [] [a,b]
@[expose] def le (a b : Pattern) : Pattern := .app "le" "<=" .bool [] [a,b]
@[expose] def sum (args : List Pattern) : Pattern := .app "add" "+" .int [] args
@[expose] def sub (a b : Pattern) : Pattern := .app "sub" "-" .int [] [a,b]
@[expose] def negInt (a : Pattern) : Pattern := .app "mul" "*" .int [] [.numeral (-1),a]
@[expose] def diff (queued : Bool) (a b : Pattern) := if queued then sum [a,negInt b] else sub a b
@[expose] def ite (s : AstSort) (c t e : Pattern) : Pattern := .app "ite" "if" s [] [c,t,e]
@[expose] def inRange (s : Store) := andP (le lo (it s.integer)) (le (it s.integer) hi)
@[expose] def specified (s : Store) : Pattern := .app "is" "is" .bool ["specified_Int"] [ua s.loaded vint]
@[expose] def whenSpecified (s : Store) := andP (notP (orP [])) (specified s)
@[expose] def field (s : Store) : Pattern :=
  .app "accessor" "get_Int" .int ["get_Int","specified_Int"] [ua s.loaded vint]

@[expose] def wrap (queued : Bool) (r width : String) : Pattern :=
  ite .int (le (it r) hi) (it r) (diff queued (it r) (it width))

/-- The raw operand and its simplified counterpart are distinct exact trees;
all fallback arms remain in the check even when this execution cannot use them. -/
@[expose] def operand (queued : Bool) (s : Store) : Pattern :=
  let input := it s.integer
  let narrow := ite .int (inRange s) input
    (ite .int unsigned (wrap queued s.unsignedRem s.unsignedWidth) (wrap queued s.signedRem s.signedWidth))
  let raw := ite .int (eq signedTy boolTy) (ite .int (eq input (.numeral 0)) (.numeral 0) (.numeral 1)) narrow
  ite vint (if queued then specified s else whenSpecified s) (spec (if queued then narrow else raw)) unspec

@[expose] def wrapLoaded (x : Pattern) : Pattern :=
  ctor "loaded_ty_base" (datatype "Loaded_ty") [ctor "base_loaded_int" (datatype "_base_Loaded_ty") [x]]

@[expose] def wvalEquation (aid : Nat) (x : Pattern) : Pattern :=
  eq (ua "wval!156" (datatype "Loaded_ty") [eventTerm aid]) (wrapLoaded x)

@[expose] def inArm (s : Store) (x : Pattern) : Pattern :=
  if s.aid == 3 then imp decision x else if s.aid == 4 then imp (notP decision) x else x

@[expose] def wrapBind (s : Store) (isUnsigned width queued : Bool) : Pattern × Pattern :=
  let d := it (if isUnsigned then s.unsignedWidth else s.signedWidth)
  let r := it (if isUnsigned then s.unsignedRem else s.signedRem)
  let lhs := if width then d else r
  let rhs := if width then
    if queued then sum [.numeral 1,hi,negInt lo] else sum [sub hi lo,.numeral 1]
    else .app "mod" "mod" .int [] [it s.integer,d]
  let body := eq lhs rhs
  let uns := if isUnsigned then unsigned else notP unsigned
  let disj := if isUnsigned then notP unsigned else unsigned
  let skip := notP (specified s)
  let formula := if !queued then inArm s (imp (whenSpecified s) (imp (notP (eq signedTy boolTy))
      (imp (notP (inRange s)) (imp uns body))))
    else if s.aid == 3 then orP [disj,inRange s,notP decision,body,skip]
    else if s.aid == 4 then
      if isUnsigned && width then orP [decision,disj,inRange s,skip,body]
      else orP [decision,disj,inRange s,body,skip]
    else orP [disj,inRange s,body,skip]
  (lhs,formula)

@[expose] def fieldBind (s : Store) (queued : Bool) : Pattern × Pattern :=
  let lhs := it s.integer
  let body := andP (specified s) (eq lhs (field s))
  let skip := notP (specified s)
  (lhs, if !queued then inArm s (imp (whenSpecified s) body)
    else if s.aid == 3 then orP [notP decision,body,skip]
    else if s.aid == 4 then orP [decision,body,skip] else orP [skip,body])

@[expose] def templates (s : Store) (queued : Bool) : List (Pattern × Pattern) :=
  let lhs := ua s.loaded vint
  [wrapBind s false false queued, wrapBind s false true queued, wrapBind s true false queued,
   wrapBind s true true queued, fieldBind s queued] ++
    (if s.aid == 1 then [(lhs,eq lhs (spec (.numeral s.literal)))]
     else (producer s.aid queued).toList.map (fun e => (lhs,e)))

private def writeSlots := [(0,248,250),(1,249,251),(3,250,252),(4,251,253)]
private def writes := [0,1,3,4]

private def rowsMatch (a m : MemoryAssertions.Capture) : Bool :=
  let roles := fun (c : MemoryAssertions.Capture) => c.rows.map fun r => (r.aid,r.tid,r.read)
  a.functionKey == m.functionKey && a.queuePrefix == m.queuePrefix && a.commonCount == m.commonCount &&
    a.genericCount == m.genericCount && a.queueCount == m.queueCount && roles a == roles m

private def rawOperands (a : MemoryAssertions.Capture) : Bool :=
  let ws := a.rows.filter (! ·.read)
  let names := (a.decls.filter (·.op == "uninterpreted")).toList.map (·.name)
  names.length == names.eraseDups.length && ws.map Row.aid == writes && ws.all fun r =>
    let expected := if r.aid == 0 then some unspec else (stores.find? (·.aid == r.aid)).map (operand false)
    matchTree a 16 r.event (eventTerm r.aid) && expected.any (matchTree a 16 r.value)

private def equations (a : MemoryAssertions.Capture) : Bool :=
  (a.groups.lookup "wval").any fun xs =>
    xs.map (fun p => (p.aid,p.genericSlot,p.queueSlot)) == writeSlots && xs.all fun p =>
      let expected := if p.aid == 0 then some unspec else (stores.find? (·.aid == p.aid)).map (operand true)
      expected.any (fun op => matchTree a 16 p.term (wvalEquation p.aid op))

private def bindSlice (c : Capture) : Bool :=
  let clauses := stores.flatMap fun s => ((s.slots.zip (templates s false)).zip (templates s true)).map
    fun ((slot,(lhs,r)),(_,q)) => (s.aid,slot,lhs,r,q)
  c.producers.length == clauses.length && (c.producers.zip clauses).all fun (p,(aid,slot,lhs,r,q)) =>
    p.aid == aid && p.slot == slot && matchTree c.ast 16 p.lhs lhs &&
    matchTree c.ast 16 p.constructed r && matchTree c.ast 16 p.queued q

/-- A structural witness only. In particular checking the queued `wval`
equation does not assume its payload or its guard is true. -/
def checked (s : Branch.Shape) (m p : MemoryAssertions.Capture) (c : Capture) : Bool :=
  s.storePayload 1 == some 17 && s.storePayload 3 == some 23 && s.storePayload 4 == some 31 &&
  c.bindCount == 81 && c.ast.groups.map Prod.fst == ["wval"] && MemoryAssertions.tablesOk c.ast &&
  rowsMatch c.ast m && rowsMatch c.ast p && rawOperands c.ast && rawOperands m && rawOperands p &&
  equations c.ast && equations m && bindSlice c

structure Linked (s : Branch.Shape) (m : MemoryAssertions.Capture)
    (p : PointerSupport.Capture) (c : Capture) : Type where
  valid : checked s m p.ast c = true

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {loc : SameLocation.Capture}
  {p : PointerSupport.Capture}

def link (_ : PointerSupport.Semantics.Attributed s m loc p) (c : Capture) : Option (Linked k.shape m p c) :=
  if h : checked k.shape m p.ast c then some ⟨h⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload
