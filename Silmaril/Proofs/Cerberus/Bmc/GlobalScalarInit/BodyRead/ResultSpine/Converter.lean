module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter

open TypedBranch TypedBranch.Skeleton ExactRf.Semantics
open TypedBranch.GuardBinding.Semantics.Decision (wireName minName maxName)

@[simp] private theorem ufLoad (rval : String) (v : ReturnJoin.Valuation) (nm : String) :
    algebra rval v "uninterpreted" (wireName nm) ExactRf.vint [] =
      some (.loadedInt (v.rf.guard.loaded (wireName nm))) := by
  have hb : ExactRf.vint ≠ .bool := by simp [ExactRf.vint, PointerSupport.vint, PointerSupport.datatype]
  have hi : ExactRf.vint ≠ .int := by simp [ExactRf.vint, PointerSupport.vint, PointerSupport.datatype]
  have hp : ExactRf.vint ≠ ExactRf.ptr := by
    simp [ExactRf.vint, ExactRf.ptr, PointerSupport.vint, PointerSupport.ptr, PointerSupport.datatype]
    decide
  simp [algebra, ReturnJoin.apply, CatSource.Semantics.apply, ExactRf.Semantics.apply, hb, hi, hp]
@[simp] private theorem ufInt (rval : String) (v : ReturnJoin.Valuation) (nm : String) :
    algebra rval v "uninterpreted" (wireName nm) .int [] = some (.int (v.rf.guard.int (wireName nm))) := by
  simp (config := {decide := true}) [algebra, ReturnJoin.apply, CatSource.Semantics.apply, ExactRf.Semantics.apply]
@[simp] private theorem ufBool (rval : String) (v : ReturnJoin.Valuation) (nm : String) :
    algebra rval v "uninterpreted" (wireName nm) .bool [] = some (.bool (v.rf.guard.bool (wireName nm))) := by
  simp [algebra, ReturnJoin.apply, CatSource.Semantics.apply, ExactRf.Semantics.apply]
@[simp] private theorem testSpec (rval : String) (v : ReturnJoin.Valuation) (l : GuardBinding.Semantics.Loaded) :
    algebra rval v "is" (wireName "specified_Int") .bool [.loadedInt l] = some (.bool l.isSpecified) := rfl
@[simp] private theorem accessor (rval : String) (v : ReturnJoin.Valuation) (l : GuardBinding.Semantics.Loaded) :
    algebra rval v "accessor" (wireName "get_Int") .int [.loadedInt l] = some (.int (v.rf.guard.field l)) := rfl
@[simp] private theorem eqVal (rval : String) (v : ReturnJoin.Valuation) (x y : Value) :
    algebra rval v "eq" (wireName "=") .bool [x,y] = some (.bool (decide (x=y))) := rfl
@[simp] private theorem negVal (rval : String) (v : ReturnJoin.Valuation) (b : Bool) :
    algebra rval v "not" (wireName "not") .bool [.bool b] = some (.bool !b) := rfl
@[simp] private theorem andVal (rval : String) (v : ReturnJoin.Valuation) (x y : Bool) :
    algebra rval v "and" (wireName "and") .bool [.bool x,.bool y] = some (.bool (x && y)) := by cases x <;> cases y <;> rfl
@[simp] private theorem orVal (rval : String) (v : ReturnJoin.Valuation) (x y : Bool) :
    algebra rval v "or" (wireName "or") .bool [.bool x,.bool y] = some (.bool (x || y)) := by cases x <;> cases y <;> rfl
@[simp] private theorem iteVal (rval : String) (v : ReturnJoin.Valuation) (s : MemoryAssertions.AstSort) (b : Bool) (x y : Value) :
    algebra rval v "ite" (wireName "if") s [.bool b,x,y] = some (if b then x else y) := rfl
@[simp] private theorem leVal (rval : String) (v : ReturnJoin.Valuation) (x y : Int) :
    algebra rval v "le" (wireName "<=") .bool [.int x,.int y] = some (.bool (decide (x ≤ y))) := rfl
@[simp] private theorem addVal (rval : String) (v : ReturnJoin.Valuation) (x y : Int) :
    algebra rval v "add" (wireName "+") .int [.int x,.int y] = some (.int (x+y)) := rfl
@[simp] private theorem mulVal (rval : String) (v : ReturnJoin.Valuation) (x y : Int) :
    algebra rval v "mul" (wireName "*") .int [.int x,.int y] = some (.int (x*y)) := rfl
@[simp] private theorem specVal (rval : String) (v : ReturnJoin.Valuation) (x : Int) :
    algebra rval v "constructor" (wireName "specified_Int") ExactRf.vint [.int x] =
      some (.loadedInt (.specified x)) := by simp [algebra, ReturnJoin.apply]
@[simp] private theorem numEval (rval : String) (v : ReturnJoin.Valuation) (a : MemoryAssertions.Capture) (n i : Nat) (z : Int)
    (h : a.terms[i]? = some (.int z)) :
    evalWith (algebra rval v) a (n+1) i = some (.int z) := by simp [evalWith,h]
@[simp] private theorem typeEval (rval : String) (v : ReturnJoin.Valuation) (a : MemoryAssertions.Capture) (n : Nat) :
    evalTreeWith (algebra rval v) a (n+6) ReturnJoin.signedType =
      some (.typeValue (.ctype WritePayload.Semantics.signedInt)) := by
  have hs : wireName "signed_ity" = "h7369676e65645f697479" := by decide
  have hi : wireName "integer_bty" = "h696e74656765725f627479" := by decide
  have hc : wireName "basic_ty" = "h62617369635f7479" := by decide
  simp (config := {decide := true}) [ReturnJoin.signedType, ExactRf.ctor, ExactRf.ctype, PointerSupport.datatype,
    evalTreeWith, algebra, ReturnJoin.apply, GuardBinding.Semantics.evalCtor, WritePayload.Semantics.signedInt, hs, hi, hc]

@[simp] private theorem unspecVal (rval : String) (v : ReturnJoin.Valuation) (ty : GuardBinding.Semantics.CType) :
    algebra rval v "constructor" (wireName "unspecified_Int") ExactRf.vint [.typeValue (.ctype ty)] =
      some (.loadedInt (.unspecified ty)) := by simp [algebra, ReturnJoin.apply]

@[simp] private theorem eventCtor (rval : String) (v : ReturnJoin.Valuation) (nm : String) (i : Nat)
    (h : PointerSupport.Semantics.eventId (wireName nm) = some i) :
    algebra rval v "constructor" (wireName nm) ExactRf.event [] = some (.event i) := by
  have h₁ : ExactRf.event ≠ PointerSupport.datatype "IntegerBaseType" := by
    simp [ExactRf.event, PointerSupport.event, PointerSupport.datatype]; decide
  have h₂ : ExactRf.event ≠ PointerSupport.datatype "IntegerType" := by
    simp [ExactRf.event, PointerSupport.event, PointerSupport.datatype]; decide
  simp [algebra, ReturnJoin.apply, CatSource.Semantics.apply, ExactRf.Semantics.apply, h₁,h₂,h]

@[simp] private theorem rvalApply (rval : String) (v : ReturnJoin.Valuation) (i : Nat) :
    algebra rval v "uninterpreted" (wireName rval) ExactRf.loaded [.event i] =
      some (.loaded (v.rf.rval i)) := by simp [algebra]

@[simp] private theorem intBase (rval : String) (v : ReturnJoin.Valuation) (x : GuardBinding.Semantics.Loaded) :
    algebra rval v "constructor" (wireName "base_loaded_int") ExactRf.base [.loadedInt x] =
      some (.base (.integer x)) := rfl

@[simp] private theorem loadedBase (rval : String) (v : ReturnJoin.Valuation) (x : WritePayload.Semantics.BaseLoaded) :
    algebra rval v "constructor" (wireName "loaded_ty_base") ExactRf.loaded [.base x] =
      some (.loaded (.base x)) := rfl

private theorem rhsInRange (rval : String) (v : ReturnJoin.Valuation) (c : Capture) (s : Names)
    (m : Nat) (z : Int) (hm : c.ast.terms[m]? = some (.int (-1)))
    (ht : v.rf.guard.loaded (wireName s.receiver) = .specified z)
    (hn : v.rf.guard.int (wireName s.n) = z)
    (hl : v.rf.guard.int (wireName minName) ≤ z) (hh : z ≤ v.rf.guard.int (wireName maxName)) :
    evalTreeWith (algebra rval v) c.ast 39 (rhs s m) = some (.loadedInt (.specified z)) := by
  simp [rhs, wrap, ExactRf.ite, ExactRf.ctor, ExactRf.andT, ExactRf.b, ExactRf.ua, ExactRf.app,
    evalTreeWith, hm, ht, hn, hl, hh, GuardBinding.Semantics.Loaded.isSpecified]

set_option maxHeartbeats 1000000 in
/-- The exact standalone converter is the identity on a specified in-range
Common payload, under one interpretation satisfying these four roots. -/
theorem return_of_read_proof {c : Capture} {s : Names} {rval : String} (k : Checked c s rval)
    (v : ReturnJoin.Valuation) (aid : Nat) (z : Int)
    (event : PointerSupport.Semantics.eventId (wireName s.event) = some aid)
    (read : v.rf.rval aid = .base (.integer (.specified z)))
    (lo : v.rf.guard.int (wireName minName) ≤ z) (hi : z ≤ v.rf.guard.int (wireName maxName))
    (commonTrue : ev rval v c k.roots.common = some (.bool true))
    (bindTrue : ev rval v c k.roots.bind = some (.bool true))
    (unpackTrue : ev rval v c k.unpack = some (.bool true))
    (returnTrue : ev rval v c k.roots.ret = some (.bool true)) :
    ev rval v c c.ret = some (.loadedInt (.specified z)) := by
  unfold ev at commonTrue bindTrue unpackTrue returnTrue ⊢
  have a := evalMatchedWith (algebra rval v) c.ast 40 _ _ k.commonExact
  rw [commonTrue] at a
  have hx : v.rf.guard.loaded (wireName s.scalar) = .specified z := by
    symm
    simpa [common, ExactRf.eq, ExactRf.ua, ExactRf.ctor, ExactRf.b, ExactRf.app, evalTreeWith,
      event, read] using a.symm
  have b := evalMatchedWith (algebra rval v) c.ast 40 _ _ k.bindExact
  rw [bindTrue] at b
  have ht : v.rf.guard.loaded (wireName s.receiver) = .specified z := by
    simpa [bind, ExactRf.eq, ExactRf.ua, ExactRf.b, ExactRf.app, evalTreeWith, hx] using b.symm
  have d := evalMatchedWith (algebra rval v) c.ast 40 _ _ k.unpackExact
  rw [unpackTrue] at d
  have hn : v.rf.guard.int (wireName s.n) = z := by
    simpa [destruct, ExactRf.orT, ExactRf.andT, ExactRf.eq, ExactRf.acc, ExactRf.b,
      ExactRf.ua, ExactRf.app, evalTreeWith, ht, GuardBinding.Semantics.Loaded.isSpecified,
      GuardBinding.Semantics.Valuation.field] using d.symm
  have r := evalMatchedWith (algebra rval v) c.ast 40 _ _ k.returnExact
  rw [returnTrue] at r
  have er := rhsInRange rval v c s k.minusOne z k.numeral ht hn lo hi
  have hr : v.rf.guard.loaded (wireName s.ret) = .specified z := by
    simpa [returnValue, ExactRf.ua, ExactRf.eq, ExactRf.b, ExactRf.app, evalTreeWith, er] using r.symm
  simpa [returnValue, ExactRf.ua, ExactRf.app, evalTreeWith, hr] using
    evalMatchedWith (algebra rval v) c.ast 40 _ _ k.resultExact

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter
