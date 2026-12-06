module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics

open GuardBinding.Semantics (Loaded)
open GuardBinding.Semantics.Decision (wireName minName maxName)
open PointerSupport (ua ctor eq decision decisionName notP arm ptr addr vint datatype eventTerm eventName)
open PointerSupport.Semantics (evalPatternWith foldMatched)

private theorem evalExact (v : Valuation) (c : Capture) (tm : Option Nat) (p : Option PointerSupport.Pattern)
    (h : exact c tm p = true) : evalRef v c tm = p.bind (evalPattern v 16) := by
  cases tm <;> cases p <;> simp_all [exact,evalRef,Option.any]
  exact foldMatched Value.int (applyDecl v) c.ast _ _ _ h

@[simp] private theorem vint_not_int : vint ≠ .int := by simp [vint,datatype]
@[simp] private theorem vint_not_bool : vint ≠ .bool := by simp [vint,datatype]
@[simp] private theorem ptr_not_int : ptr ≠ .int := by simp [ptr,datatype]
@[simp] private theorem ptr_not_bool : ptr ≠ .bool := by simp [ptr,datatype]
@[simp] private theorem vint_not_ptr : vint ≠ ptr := by
  simpa [vint,ptr,datatype] using (show wireName "Loaded_Int" ≠ wireName "Ptr_PNVI" from by decide)
@[simp] private theorem vint_not_addr : vint ≠ addr := by
  simpa [vint,addr,datatype] using (show wireName "Loaded_Int" ≠ wireName "Addr_PNVI" from by decide)
@[simp] private theorem ibase_not_event : datatype "IntegerBaseType" ≠ PointerSupport.event := by
  simpa [PointerSupport.event,datatype] using
    (show wireName "IntegerBaseType" ≠ wireName "Event" from by decide)

set_option maxHeartbeats 800000 in
private theorem loaded_input (v : Valuation) (i : Ordinary) (act : active v i = true)
    (sat : (queuedPattern i 5).bind (evalPattern v 16) = some (.bool true)) :
    v.guard.loaded (wireName (store i).loaded) = .specified (store i).literal := by
  fin_cases i
  · simpa (config := { decide := true }) [queuedPattern,store,stores,templates,eq,spec,ua,ctor,
      evalPattern,evalPatternWith,applyDecl,PointerSupport.Semantics.applyDecl,List.mapM_cons,
      Value.asCore] using sat
  · have chosen : v.pnvi.decision = true := act
    have h : v.pnvi.guard.bool (wireName decisionName) = true := chosen
    simp (config := { decide := true }) [queuedPattern,store,stores,templates,PointerSupport.producer,
      PointerSupport.pointer,PointerSupport.arm,decision,notP,PointerSupport.globalAlias,eq,ua,ctor,
      evalPattern,evalPatternWith,applyDecl,PointerSupport.Semantics.applyDecl,List.mapM_cons,
      Value.asCore,Value.asBool,h] at sat
    exact sat.2
  · have h' : !v.pnvi.decision = true := act
    have chosen : v.pnvi.decision = false := by simpa using h'
    have h : v.pnvi.guard.bool (wireName decisionName) = false := chosen
    simp (config := { decide := true }) [queuedPattern,store,stores,templates,PointerSupport.producer,
      PointerSupport.pointer,PointerSupport.arm,decision,PointerSupport.globalAlias,eq,ua,ctor,
      evalPattern,evalPatternWith,applyDecl,PointerSupport.Semantics.applyDecl,List.mapM_cons,
      Value.asCore,Value.asBool,h] at sat
    exact sat.2

set_option maxHeartbeats 800000 in
private theorem input_index (v : Valuation) (i : Ordinary) (act : active v i = true)
    (loaded : v.guard.loaded (wireName (store i).loaded) = .specified (store i).literal)
    (sat : (queuedPattern i 4).bind (evalPattern v 16) = some (.bool true)) :
    v.guard.int (wireName (store i).integer) = (store i).literal := by
  fin_cases i <;> simp [store,stores,Valuation.guard] at loaded
  · simpa [queuedPattern,store,stores,templates,fieldBind,andP,orP,specified,field,notP,eq,it,ua,
      evalPattern,evalPatternWith,applyDecl,PointerSupport.Semantics.applyDecl,List.mapM_cons,
      Value.asCore,Value.asBool,loaded,GuardBinding.Semantics.Valuation.field,
      Loaded.isSpecified] using sat
  · have chosen : v.pnvi.decision = true := act
    have h : v.pnvi.guard.bool (wireName decisionName) = true := chosen
    simpa [queuedPattern,store,stores,templates,fieldBind,andP,orP,specified,field,notP,eq,it,ua,
      evalPattern,evalPatternWith,applyDecl,PointerSupport.Semantics.applyDecl,List.mapM_cons,
      Value.asCore,Value.asBool,loaded,GuardBinding.Semantics.Valuation.field,Loaded.isSpecified,
      decision,h] using sat
  · have h' : !v.pnvi.decision = true := act
    have chosen : v.pnvi.decision = false := by simpa using h'
    have h : v.pnvi.guard.bool (wireName decisionName) = false := chosen
    simpa [queuedPattern,store,stores,templates,fieldBind,andP,orP,specified,field,notP,eq,it,ua,
      evalPattern,evalPatternWith,applyDecl,PointerSupport.Semantics.applyDecl,List.mapM_cons,
      Value.asCore,Value.asBool,loaded,GuardBinding.Semantics.Valuation.field,Loaded.isSpecified,
      decision,h] using sat

private theorem event_value (v : Valuation) (a : Nat) (h : a < 6) (fuel : Nat) :
    evalPattern v (fuel+1) (eventTerm a) = some (.core (.event a)) := by
  simp [eventTerm,ctor,evalPattern,evalPatternWith,applyDecl,
    PointerSupport.Semantics.eventIdExact a h]

private theorem unspec_value (v : Valuation) (fuel : Nat) :
    evalPattern v (fuel+5) unspec = some (.loaded (.unspecified signedInt)) := by
  simp (config := { decide := true }) [unspec,signedTy,ctype,ctor,signedInt,evalPattern,evalPatternWith,
    applyDecl,List.mapM_cons]

set_option maxHeartbeats 1500000 in
private theorem operand_value (v : Valuation) (s : Store) (z : Int)
    (loaded : v.guard.loaded (wireName s.loaded) = .specified z)
    (num : v.guard.int (wireName s.integer) = z)
    (low : v.guard.int (wireName minName) ≤ z) (high : z ≤ v.guard.int (wireName maxName)) :
    evalPattern v 13 (operand true s) = some (.loaded (.specified z)) := by
  simp (config := { decide := true }) [operand,ite,spec,specified,inRange,wrap,diff,andP,le,it,lo,hi,
    unsigned,sum,negInt,evalPattern,evalPatternWith,applyDecl,PointerSupport.Semantics.applyDecl,
    ctor,ua,List.mapM_cons,Value.asCore,Loaded.isSpecified,loaded,num,low,high,unspec,signedTy,ctype]

private theorem wval_eq_eval (v : Valuation) (a : Nat) (h : a < 6)
    (p : PointerSupport.Pattern) (z : Loaded)
    (value : evalPattern v 13 p = some (.loaded z)) :
    evalPattern v 16 (wvalEquation a p) = some (.bool (decide (v.wval a = .int z))) := by
  have ev := event_value v a h 13
  change evalPatternWith Value.int (applyDecl v) 14 (eventTerm a) = _ at ev
  change evalPatternWith Value.int (applyDecl v) 13 p = _ at value
  -- Reduce only the outer wrappers; the operand is the actual matched subtree.
  simp (config := { decide := true }) [wvalEquation,eq,ua,wrapLoaded,ctor,evalPattern,evalPatternWith,
    List.mapM_cons,applyDecl,LoadedTy.int,ev,value]
  by_cases hval : v.wval a = .base (.integer z) <;> simp [hval]

variable {s : Branch.Shape} {m : MemoryAssertions.Capture} {p : PointerSupport.Capture} {c : Capture}

theorem initialProof (l : Attributed s m p c) (v : Valuation)
    (sat : evalRef v c (common c 0) = some (.bool true)) : v.wval 0 = .int (.unspecified signedInt) := by
  have h := (evalExact v c _ _ l.terms.2.1).symm.trans sat
  change evalPattern v 16 (wvalEquation 0 unspec) = _ at h
  rw [wval_eq_eval v 0 (by decide) unspec _ (unspec_value v 8)] at h
  simpa using h

theorem ordinaryProof (l : Attributed s m p c) (v : Valuation) (sat : Holds v c)
    (i : Ordinary) (act : active v i = true)
    (low : v.guard.int (wireName minName) ≤ (store i).literal)
    (high : (store i).literal ≤ v.guard.int (wireName maxName)) :
    v.wval (store i).aid = .int (.specified (store i).literal) := by
  have mat j := (evalExact v c _ _ (l.terms.1 i j)).symm.trans (sat.1 i j)
  have loaded := loaded_input v i act (mat 5)
  have num := input_index v i act loaded (mat 4)
  have val := operand_value v (store i) (store i).literal loaded num low high
  have aid : (store i).aid < 6 := by fin_cases i <;> decide
  have h := (evalExact v c _ _ (l.terms.2.2 i)).symm.trans (sat.2.2 i)
  change evalPattern v 16 (wvalEquation (store i).aid (operand true (store i))) = _ at h
  rw [wval_eq_eval v _ aid _ _ val] at h
  simpa using h

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {joint : Dependencies.StaticActivity k d g} {b : TargetBounds.Capture}

theorem activeProof (l : Attributed k.shape m p c) (target : TargetBounds.Linked joint m b)
    (v : Valuation) (sat : Holds v c) (bounds : TargetBounds.Holds b v.guard)
    (i : Ordinary) (act : active v i = true) : v.wval (store i).aid = .int (.specified (store i).literal) := by
  have h := (target.forces v.guard bounds).1
  have hl := h.1.trans target.minShape
  have hh := h.2.trans target.maxShape
  apply ordinaryProof l v sat i act
  · rw [hl]; fin_cases i <;> decide
  · rw [hh]; fin_cases i <;> decide

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics
