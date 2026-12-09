module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter

open TypedBranch.Skeleton ExactRf
open TypedBranch.GuardBinding.Semantics.Decision (wireName minName maxName unsignedName)

/-- The converter locals are independent inputs to the syntax check; they
are not selected by taking the yes/no branches of the asserted return. -/
structure Names where
  receiver : String
  scalar : String
  ret : String
  event : String
  n : String
  unsignedR : String
  unsignedDelta : String
  signedR : String
  signedDelta : String

abbrev input (s : Names) := ua vint s.receiver
abbrev number (s : Names) := ua .int s.n
abbrev specified (s : Names) := Tree.test vint "specified_Int" [.int] (input s)
abbrev lower := ua .int minName
abbrev upper := ua .int maxName

def destruct (s : Names) : Tree :=
  orT [b "not" "not" [specified s],
    andT [specified s, eq (number s) (acc .int "get_Int" "specified_Int" (input s))]]

def common (s : Names) (rval : String) : Tree :=
  eq (ua loaded rval [ctor event s.event []])
    (ctor loaded "loaded_ty_base" [ctor base "base_loaded_int" [ua vint s.scalar]])

def bind (s : Names) : Tree := eq (input s) (ua vint s.scalar)

def returnValue (s : Names) : Tree := ua vint s.ret

def wrap (m : Nat) (r delta : String) : Tree :=
  let x := ua .int r
  ite .int (b "le" "<=" [x,upper]) x
    (app .int "add" "+" [x,app .int "mul" "*" [.ref .int m,ua .int delta]])

/-- Independent expected signed-int converter syntax, including the two
out-of-range arms and the exact unspecified signed-int constructor. -/
def rhs (s : Names) (minusOne : Nat) : Tree :=
  let n := number s
  ite vint (specified s)
    (ctor vint "specified_Int" [ite .int (andT [b "le" "<=" [lower,n],b "le" "<=" [n,upper]]) n
      (ite .int (ua .bool unsignedName) (wrap minusOne s.unsignedR s.unsignedDelta)
        (wrap minusOne s.signedR s.signedDelta))])
    (ctor vint "unspecified_Int" [ReturnJoin.signedType])

structure Checked (c : Capture) (s : Names) (rval : String) where
  roots : Assertions.Checked c rval
  minusOne : Nat
  unpack : Nat
  atUnpack : atSlot c c.destructSlot = some unpack
  numeral : c.ast.terms[minusOne]? = some (.int (-1))
  unpackExact : matchesTree c.ast 40 unpack (destruct s) = true
  rhsExact : matchesTree c.ast 40 c.converted (rhs s minusOne) = true
  commonExact : matchesTree c.ast 40 roots.common (common s rval) = true
  bindExact : matchesTree c.ast 40 roots.bind (bind s) = true
  returnExact : matchesTree c.ast 40 roots.ret (eq (returnValue s) (rhs s minusOne)) = true
  resultExact : matchesTree c.ast 40 c.ret (returnValue s) = true

def check (c : Capture) (s : Names) (rval : String) (m : Nat) : Option (Checked c s rval) := do
  let roots ← Assertions.check c rval
  let d ← resolve c c.destructSlot
  match h : c.ast.terms[m]? with
  | some (.int z) =>
    if hz : z = -1 then
      if hm : matchesTree c.ast 40 d.val (destruct s) = true ∧
          matchesTree c.ast 40 c.converted (rhs s m) = true ∧
          matchesTree c.ast 40 roots.common (common s rval) = true ∧
          matchesTree c.ast 40 roots.bind (bind s) = true ∧
          matchesTree c.ast 40 roots.ret (eq (returnValue s) (rhs s m)) = true ∧
          matchesTree c.ast 40 c.ret (returnValue s) = true then
        let ⟨des,conv,rd,bind,ret,result⟩ := hm
        some ⟨roots,m,d.val,d.property,hz ▸ h,des,conv,rd,bind,ret,result⟩
      else none
    else none
  | _ => none

/-- Reuse the typed arithmetic and constructor interpreter only. No CAT
selection, six-row read selector, or six-row ReturnJoin slice is used. -/
def algebra (rval : String) (v : ReturnJoin.Valuation) : PointerSupport.Semantics.Algebra ExactRf.Semantics.Value :=
  fun op name sort args => match op, args with
    | "uninterpreted", [.event i] =>
      if name = wireName rval then some (.loaded (v.rf.rval i)) else ReturnJoin.apply v op name sort args
    | _, _ => ReturnJoin.apply v op name sort args

abbrev ev (rval : String) (v : ReturnJoin.Valuation) (c : Capture) := ExactRf.Semantics.evalWith (algebra rval v) c.ast 40


end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter
