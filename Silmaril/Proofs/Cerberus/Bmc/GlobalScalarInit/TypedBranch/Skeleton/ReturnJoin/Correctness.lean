module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms

public section

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton
open ReturnJoin ExactRf.Semantics

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin

open GuardBinding.Semantics.Decision (wireName)

@[simp] private theorem ufLoad (v : Valuation) (nm : String) :
    apply v "uninterpreted" (wireName nm) ExactRf.vint [] =
      some (.loadedInt (v.rf.guard.loaded (wireName nm))) := by
  have hb : ExactRf.vint ≠ .bool := by simp [ExactRf.vint, PointerSupport.vint, PointerSupport.datatype]
  have hi : ExactRf.vint ≠ .int := by simp [ExactRf.vint, PointerSupport.vint, PointerSupport.datatype]
  have hp : ExactRf.vint ≠ ExactRf.ptr := by
    simp [ExactRf.vint, ExactRf.ptr, PointerSupport.vint, PointerSupport.ptr, PointerSupport.datatype]
    decide
  simp [apply, CatSource.Semantics.apply, ExactRf.Semantics.apply, hb, hi, hp]
@[simp] private theorem ufInt (v : Valuation) (nm : String) :
    apply v "uninterpreted" (wireName nm) .int [] = some (.int (v.rf.guard.int (wireName nm))) := by
  simp (config := {decide := true}) [apply, CatSource.Semantics.apply, ExactRf.Semantics.apply]
@[simp] private theorem ufBool (v : Valuation) (nm : String) :
    apply v "uninterpreted" (wireName nm) .bool [] = some (.bool (v.rf.guard.bool (wireName nm))) := by
  simp [apply, CatSource.Semantics.apply, ExactRf.Semantics.apply]
@[simp] private theorem testSpec (v : Valuation) (l : GuardBinding.Semantics.Loaded) :
    apply v "is" (wireName "specified_Int") .bool [.loadedInt l] = some (.bool l.isSpecified) := rfl
@[simp] private theorem accessor (v : Valuation) (l : GuardBinding.Semantics.Loaded) :
    apply v "accessor" (wireName "get_Int") .int [.loadedInt l] = some (.int (v.rf.guard.field l)) := rfl
@[simp] private theorem eqVal (v : Valuation) (x y : Value) :
    apply v "eq" (wireName "=") .bool [x,y] = some (.bool (decide (x=y))) := rfl
@[simp] private theorem negVal (v : Valuation) (b : Bool) :
    apply v "not" (wireName "not") .bool [.bool b] = some (.bool !b) := rfl
@[simp] private theorem andVal (v : Valuation) (x y : Bool) :
    apply v "and" (wireName "and") .bool [.bool x,.bool y] = some (.bool (x && y)) := by cases x <;> cases y <;> rfl
@[simp] private theorem orVal (v : Valuation) (x y : Bool) :
    apply v "or" (wireName "or") .bool [.bool x,.bool y] = some (.bool (x || y)) := by cases x <;> cases y <;> rfl
@[simp] private theorem iteVal (v : Valuation) (s : MemoryAssertions.AstSort) (b : Bool) (x y : Value) :
    apply v "ite" (wireName "if") s [.bool b,x,y] = some (if b then x else y) := rfl
@[simp] private theorem leVal (v : Valuation) (x y : Int) :
    apply v "le" (wireName "<=") .bool [.int x,.int y] = some (.bool (decide (x ≤ y))) := rfl
@[simp] private theorem addVal (v : Valuation) (x y : Int) :
    apply v "add" (wireName "+") .int [.int x,.int y] = some (.int (x+y)) := rfl
@[simp] private theorem mulVal (v : Valuation) (x y : Int) :
    apply v "mul" (wireName "*") .int [.int x,.int y] = some (.int (x*y)) := rfl
@[simp] private theorem specVal (v : Valuation) (x : Int) :
    apply v "constructor" (wireName "specified_Int") ExactRf.vint [.int x] =
      some (.loadedInt (.specified x)) := by simp [apply]
@[simp] private theorem numEval (v : Valuation) (s : Slice) (n i : Nat) (z : Int)
    (h : s.ast.terms[i]? = some (.int z)) :
    evalWith (apply v) s.ast (n+1) i = some (.int z) := by simp [evalWith,h]
@[simp] private theorem typeEval (v : Valuation) (s : Slice) :
    evalTreeWith (apply v) s.ast 53 signedType =
      some (.typeValue (.ctype WritePayload.Semantics.signedInt)) := by
  have hs : wireName "signed_ity" = "h7369676e65645f697479" := by decide
  have hi : wireName "integer_bty" = "h696e74656765725f627479" := by decide
  have hc : wireName "basic_ty" = "h62617369635f7479" := by decide
  simp (config := {decide := true}) [signedType, ExactRf.ctor, ExactRf.ctype, PointerSupport.datatype,
    evalTreeWith, apply, GuardBinding.Semantics.evalCtor, WritePayload.Semantics.signedInt, hs, hi, hc]

@[simp] private theorem unspecVal (v : Valuation) (ty : GuardBinding.Semantics.CType) :
    apply v "constructor" (wireName "unspecified_Int") ExactRf.vint [.typeValue (.ctype ty)] =
      some (.loadedInt (.unspecified ty)) := by simp [apply]

private theorem destructEval (v : Valuation) (s : Slice) (z : Int)
    (h : v.rf.guard.loaded (wireName inputName) = .specified z) :
    evalTree v s destructTree = some (.bool (decide (v.rf.guard.int (wireName nName) = z))) := by
  simp [evalTree, destructTree, neg, isSpecified, inputTerm, nTerm, field,
    ExactRf.orT, ExactRf.andT, ExactRf.eq, ExactRf.acc, ExactRf.b, ExactRf.ua, ExactRf.app,
    evalTreeWith, h, GuardBinding.Semantics.Loaded.isSpecified, GuardBinding.Semantics.Valuation.field]

private theorem rhsEval (v : Valuation) (s : Slice) (m : Nat) (z : Int)
    (hm : s.ast.terms[m]? = some (.int (-1)))
    (ht : v.rf.guard.loaded (wireName inputName) = .specified z)
    (hn : v.rf.guard.int (wireName nName) = z)
    (hl : v.rf.guard.int (wireName GuardBinding.Semantics.Decision.minName) ≤ z)
    (hh : z ≤ v.rf.guard.int (wireName GuardBinding.Semantics.Decision.maxName)) :
    evalTreeWith (apply v) s.ast 55 (rhsTree m) = some (.loadedInt (.specified z)) := by
  simp [rhsTree, converted, le, inRange, isSpecified, inputTerm, nTerm,
    loTerm, hiTerm, unsignedTerm, rTerm, dTerm, ExactRf.ite, ExactRf.ctor, ExactRf.andT,
    ExactRf.b, ExactRf.ua, ExactRf.app, evalTreeWith, hm, ht, hn,
    hl, hh, GuardBinding.Semantics.Loaded.isSpecified]

private theorem loadEval (v : Valuation) (s : Slice) :
    evalTree v s (ExactRf.eq inputTerm primitiveTerm) = some (.bool
      (decide (v.rf.guard.loaded (wireName inputName) = primitive v.rf 1))) := by
  simp [evalTree, ExactRf.eq, ExactRf.b, ExactRf.app, inputTerm, primitiveTerm, ExactRf.ua,
    evalTreeWith, primitive]
  exact decide_eq_decide.mpr Iff.rfl

set_option maxHeartbeats 800000 in
theorem original_eq (v : Valuation) (s : Slice) (c : Core s) (z : Int)
    (p : primitive v.rf 1 = .specified z)
    (lo : v.rf.guard.int (wireName GuardBinding.Semantics.Decision.minName) ≤ z)
    (hi : z ≤ v.rf.guard.int (wireName GuardBinding.Semantics.Decision.maxName))
    (load : eval v s c.load.installed = some (.bool true))
    (unpack : eval v s c.destruct.installed = some (.bool true))
    (bind : eval v s c.binding.installed = some (.bool true)) :
    eval v s s.original = eval v s s.primitive := by
  have hm := evalMatchedWith (apply v) s.ast 56 _ _ c.loadEq
  change eval v s c.load.installed = evalTree v s (ExactRf.eq inputTerm primitiveTerm) at hm
  rw [load, loadEval v s] at hm
  have ht : v.rf.guard.loaded (wireName inputName) = .specified z := by
    simpa [p] using hm.symm
  have hn := evalMatchedWith (apply v) s.ast 56 _ _ c.unpack
  change eval v s c.destruct.installed = evalTree v s destructTree at hn
  rw [unpack, destructEval v s z ht] at hn
  have hn' : v.rf.guard.int (wireName nName) = z := by simpa using hn.symm
  have hb := evalMatchedWith (apply v) s.ast 56 _ _ c.ret
  change eval v s c.binding.installed = evalTree v s (ExactRf.eq retTerm (rhsTree c.minusOne)) at hb
  rw [bind] at hb
  have er := rhsEval v s c.minusOne z c.numeral ht hn' lo hi
  have hr : v.rf.guard.loaded (wireName retName) = .specified z := by
    simpa [evalTree, ExactRf.eq, ExactRf.b, ExactRf.app, evalTreeWith, retTerm, ExactRf.ua, er] using hb.symm
  rw [show eval v s s.original = evalTree v s retTerm from evalMatchedWith (apply v) s.ast 56 _ _ c.original,
    show eval v s s.primitive = evalTree v s primitiveTerm from evalMatchedWith (apply v) s.ast 56 _ _ c.primitive]
  simp [evalTree, evalTreeWith, retTerm, primitiveTerm, ExactRf.ua, ExactRf.app, hr] at ⊢
  simpa [primitive] using p.symm

theorem original_selected (v : Valuation) (s : Slice) (c : Core s) (h : CatSource.Semantics.Selected v)
    (lo : v.rf.guard.int (wireName GuardBinding.Semantics.Decision.minName) ≤ 23)
    (hi : 23 ≤ v.rf.guard.int (wireName GuardBinding.Semantics.Decision.maxName))
    (load : eval v s c.load.installed = some (.bool true))
    (unpack : eval v s c.destruct.installed = some (.bool true))
    (bind : eval v s c.binding.installed = some (.bool true)) :
    eval v s s.original = some (.loadedInt (.specified 23)) := by
  rw [original_eq v s c 23 h.resultValue lo hi load unpack bind]
  rw [show eval v s s.primitive = evalTree v s primitiveTerm from evalMatchedWith (apply v) s.ast 56 _ _ c.primitive]
  simpa [evalTree, evalTreeWith, primitiveTerm, ExactRf.ua, ExactRf.app, primitive] using h.resultValue

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin
