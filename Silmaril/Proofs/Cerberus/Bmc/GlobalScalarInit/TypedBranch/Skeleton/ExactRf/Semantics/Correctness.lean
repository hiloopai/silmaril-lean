module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics

open GuardBinding.Semantics (Loaded)
open GuardBinding.Semantics.Decision (wireName minName maxName)
open MemoryAssertions (AstSort)
open PointerSupport (datatype)
open WritePayload.Semantics (LoadedTy BaseLoaded)

private theorem map_eval {α β γ : Type} (f : α → Option γ) (g : β → Option γ) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ a b, (a,b) ∈ xs.zip ys → f a = g b) → xs.mapM f = ys.mapM g := by
  intro xs
  induction xs with
  | nil => intro ys h _; cases ys <;> simp_all
  | cons a xs ih =>
    intro ys h agree
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.mapM_cons]
      rw [agree a b (by simp), ih ys (by simpa using h)]
      intro x y p
      exact agree x y (by simp [p])

theorem foldProof (algebra : PointerSupport.Semantics.Algebra Value) (a : MemoryAssertions.Capture) :
    ∀ fuel i t, matchesTree a fuel i t = true → evalWith algebra a fuel i = evalTreeWith algebra a fuel t := by
  intro fuel
  induction fuel with
  | zero => simp [matchesTree]
  | succ n ih =>
    intro i t h
    cases t with
    | ref s ref =>
      have e : i = ref := by
        simp only [matchesTree, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1
      simp [e,evalTreeWith]
    | test s name dom x =>
      cases e : a.terms[i]? with
      | none => simp [matchesTree,MemoryAssertions.Capture.app,e] at h
      | some nd =>
        cases nd with
        | int z => simp [matchesTree,MemoryAssertions.Capture.app,e] at h
        | app id ys =>
          cases ds : a.decls[id]? with
          | none => simp [matchesTree,MemoryAssertions.Capture.app,e,ds] at h
          | some d =>
            have happ : a.app i = some (d,ys) := by simp [MemoryAssertions.Capture.app,e,ds]
            simp only [matchesTree,happ,Option.any,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
            rcases h with ⟨⟨⟨⟨⟨op,_⟩,range⟩,_⟩,tag⟩,args⟩
            cases ys with
            | nil => simp at args
            | cons y tail =>
              cases tail with
              | cons _ _ => simp at args
              | nil =>
                cases ht : testerCtor a d.parameters with
                | none => simp [ht] at tag
                | some ctor =>
                  simp only [ht,Bool.and_eq_true,beq_iff_eq] at tag
                  have hn := tag.1.1.1
                  simp [evalWith,evalTreeWith,e,ds,range,op,ht,hn,List.mapM_cons,ih _ _ args]
                  cases evalTreeWith algebra a n x <;> rfl
    | app s op name params xs =>
      cases e : a.terms[i]? with
      | none => simp [matchesTree,MemoryAssertions.Capture.app,e] at h
      | some nd =>
        cases nd with
        | int z => simp [matchesTree,MemoryAssertions.Capture.app,e] at h
        | app id ys =>
          cases ds : a.decls[id]? with
          | none => simp [matchesTree,MemoryAssertions.Capture.app,e,ds] at h
          | some d =>
            have happ : a.app i = some (d,ys) := by simp [MemoryAssertions.Capture.app,e,ds]
            simp only [matchesTree,happ,Option.any,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
            rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨nonTest,hop⟩,hname⟩,_⟩,hs⟩,_⟩,_⟩,hl⟩,args⟩
            have ea := map_eval (evalWith algebra a n) (evalTreeWith algebra a n) ys xs hl
              (fun j x mem => ih j x ((List.all_eq_true.mp args) _ mem))
            simp [evalWith,evalTreeWith,e,ds,hop,hname,hs,nonTest,ea]

private theorem term_eval (v : Valuation) (c : Capture) (group : String) (i : Event) (p : Tree)
    (h : checkTerm c group i p = true) : evalTerm v c group i = evalTree v c.ast 40 p := by
  cases tm : term c group i <;> simp [checkTerm,evalTerm,tm] at h ⊢
  exact foldProof (apply v) c.ast 40 _ p h

@[simp] private theorem op_literalTrue (v : Valuation)  :
    apply v "true" (wireName "true") .bool [] = some (.bool true) := rfl
@[simp] private theorem op_ufBool (v : Valuation) (nm : String) :
    apply v "uninterpreted" nm .bool [] = some (.bool (v.guard.bool nm)) := by simp [apply]
@[simp] private theorem op_ufInt (v : Valuation) (nm : String) :
    apply v "uninterpreted" nm .int [] = some (.int (v.guard.int nm)) := by simp [apply]
@[simp] private theorem ptr_ne_bool : ptr ≠ .bool := by simp [ptr,PointerSupport.ptr,datatype]
@[simp] private theorem ptr_ne_int : ptr ≠ .int := by simp [ptr,PointerSupport.ptr,datatype]
@[simp] private theorem vint_ne_bool : vint ≠ .bool := by simp [vint,PointerSupport.vint,datatype]
@[simp] private theorem vint_ne_int : vint ≠ .int := by simp [vint,PointerSupport.vint,datatype]
@[simp] private theorem vint_ne_ptr : vint ≠ ptr := by
  simpa [vint,ptr,PointerSupport.vint,PointerSupport.ptr,datatype] using
    (show wireName "Loaded_Int" ≠ wireName "Ptr_PNVI" from by decide)
@[simp] private theorem evType_ne_event : eventType ≠ event := by
  simpa [eventType,event,PointerSupport.event,datatype] using
    (show wireName "EventType" ≠ wireName "Event" from by decide)

@[simp] private theorem op_ufPtr (v : Valuation) (nm : String) :
    apply v "uninterpreted" nm ptr [] = some (.pointer (v.pnvi.pointer nm)) := by
  simp (config := { decide := true }) [apply]
@[simp] private theorem op_ufLoadedInt (v : Valuation) (nm : String) :
    apply v "uninterpreted" nm vint [] = some (.loadedInt (v.guard.loaded nm)) := by
  simp (config := { decide := true }) [apply]
@[simp] private theorem op_inverse (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "rf_inv!155") event [.event i] = some (.event (v.inverse i).val) := rfl
@[simp] private theorem op_guard (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "guard!162") .bool [.event i] = some (.bool (v.act i)) := rfl
@[simp] private theorem op_type (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "etype!161") eventType [.event i] = some (.eventType (v.ty i)) := rfl
@[simp] private theorem op_write (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "wval!156") loaded [.event i] = some (.loaded (v.write.wval i)) := rfl
@[simp] private theorem op_rval (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "rval!157") loaded [.event i] = some (.loaded (v.rval i)) := rfl
@[simp] private theorem op_addr (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "addr!159") addr [.event i] = some (.address (v.pnvi.location.baseIndex i)) := rfl
@[simp] private theorem op_loc (v : Valuation) (i j : Nat) :
    apply v "uninterpreted" (wireName "same_loc!154") .bool [.event i,.event j] = some (.bool (v.pnvi.location.sameLoc i j)) := rfl
@[simp] private theorem op_baseWrap (v : Valuation) (x : BaseLoaded) :
    apply v "constructor" (wireName "loaded_ty_base") loaded [.base x] = some (.loaded (.base x)) := rfl
@[simp] private theorem op_intWrap (v : Valuation) (x : Loaded) :
    apply v "constructor" (wireName "base_loaded_int") base [.loadedInt x] = some (.base (.integer x)) := rfl
@[simp] private theorem op_getBase (v : Valuation) (x : LoadedTy) :
    apply v "accessor" (wireName "_loaded_ty_base") base [.loaded x] = some (.base (v.selectors.getBase x)) := rfl
@[simp] private theorem op_getArray (v : Valuation) (x : LoadedTy) :
    apply v "accessor" (wireName "_loaded_ty_array") varray [.loaded x] = some (.loadedArray (v.selectors.getArray x)) := rfl
@[simp] private theorem op_getIntPayload (v : Valuation) (x : BaseLoaded) :
    apply v "accessor" (wireName "_base_loaded_int") vint [.base x] = some (.loadedInt (v.selectors.getIntPayload x)) := rfl
@[simp] private theorem op_getPtrPayload (v : Valuation) (x : BaseLoaded) :
    apply v "accessor" (wireName "_base_loaded_ptr") vptr [.base x] = some (.loadedPointer (v.selectors.getPtrPayload x)) := rfl
@[simp] private theorem op_getArrayContents (v : Valuation) (s : AstSort) (x : Nat) :
    apply v "accessor" (wireName ("get_" ++ arrayName)) s [.loadedArray x] = some (.array x) := rfl
@[simp] private theorem op_getInt (v : Valuation) (x : Loaded) :
    apply v "accessor" (wireName "get_Int") .int [.loadedInt x] = some (.int (v.guard.field x)) := rfl
@[simp] private theorem op_getAddr (v : Valuation) (x : PointerSupport.Semantics.Pointer) :
    apply v "accessor" (wireName "get_addr") addr [.pointer x] = some (.address x.index) := rfl
@[simp] private theorem op_getIndex (v : Valuation) (x : Int) :
    apply v "accessor" (wireName "get_index_pnvi") .int [.address x] = some (.int x) := rfl
@[simp] private theorem op_select (v : Valuation) (x : Nat) (i : Int) :
    apply v "select" (wireName "select") base [.array x,.int i] = some (.base (v.selectors.select x i)) := rfl
@[simp] private theorem op_testBase (v : Valuation) (x : BaseLoaded) :
    apply v "is" (wireName "loaded_ty_base") .bool [.loaded (.base x)] = some (.bool true) := rfl
@[simp] private theorem op_testInt (v : Valuation) (x : Loaded) :
    apply v "is" (wireName "base_loaded_int") .bool [.base (.integer x)] = some (.bool true) := rfl
@[simp] private theorem op_testPtr (v : Valuation) (x : Loaded) :
    apply v "is" (wireName "base_loaded_ptr") .bool [.base (.integer x)] = some (.bool false) := rfl
@[simp] private theorem op_specified (v : Valuation) (x : Loaded) :
    apply v "is" (wireName "specified_Int") .bool [.loadedInt x] = some (.bool x.isSpecified) := rfl
@[simp] private theorem op_unspecified (v : Valuation) (x : Loaded) :
    apply v "is" (wireName "unspecified_Int") .bool [.loadedInt x] = some (.bool !x.isSpecified) := rfl
@[simp] private theorem op_testPointerSpecified (v : Valuation) (x : Nat) :
    apply v "is" (wireName "specified_Ptr_PNVI") .bool [.loadedPointer x] = some (.bool (v.selectors.ptrSpecified x)) := rfl
@[simp] private theorem op_testPointerUnspecified (v : Valuation) (x : Nat) :
    apply v "is" (wireName "unspecified_Ptr_PNVI") .bool [.loadedPointer x] = some (.bool !(v.selectors.ptrSpecified x)) := rfl
@[simp] private theorem op_testArraySpecified (v : Valuation) (x : Nat) :
    apply v "is" (wireName ("specified_" ++ arrayName)) .bool [.loadedArray x] = some (.bool (v.selectors.arraySpecified x)) := rfl
@[simp] private theorem op_testArrayUnspecified (v : Valuation) (x : Nat) :
    apply v "is" (wireName ("unspecified_" ++ arrayName)) .bool [.loadedArray x] = some (.bool !(v.selectors.arraySpecified x)) := rfl
@[simp] private theorem op_ite (v : Valuation) (s : AstSort) (b : Bool) (x y : Value) :
    apply v "ite" (wireName "if") s [.bool b,x,y] = some (if b then x else y) := rfl
@[simp] private theorem op_le (v : Valuation) (x y : Int) :
    apply v "le" (wireName "<=") .bool [.int x,.int y] = some (.bool (decide (x ≤ y))) := rfl
@[simp] private theorem op_ge (v : Valuation) (x y : Int) :
    apply v "ge" (wireName ">=") .bool [.int x,.int y] = some (.bool (decide (y ≤ x))) := rfl
@[simp] private theorem op_sub (v : Valuation) (x y : Int) :
    apply v "sub" (wireName "-") .int [.int x,.int y] = some (.int (x-y)) := rfl
private theorem op_eq (v : Valuation) (x y : Value) :
    apply v "eq" (wireName "=") .bool [x,y] = some (.bool (decide (x = y))) := rfl
@[simp] private theorem op_eqType (v : Valuation) (x y : EventType) :
    apply v "eq" (wireName "=") .bool [.eventType x,.eventType y] = some (.bool (decide (x = y))) := by
  rw [op_eq]
  exact congrArg (some ∘ Value.bool) (decide_eq_decide.mpr (by simp))

@[simp] private theorem op_eqBool (v : Valuation) (x y : Bool) :
    apply v "eq" (wireName "=") .bool [.bool x,.bool y] = some (.bool (decide (x = y))) := by
  rw [op_eq]
  exact congrArg (some ∘ Value.bool) (decide_eq_decide.mpr (by simp))

@[simp] private theorem op_eqLoaded (v : Valuation) (x y : LoadedTy) :
    apply v "eq" (wireName "=") .bool [.loaded x,.loaded y] = some (.bool (decide (x = y))) := by
  rw [op_eq]
  exact congrArg (some ∘ Value.bool) (decide_eq_decide.mpr (by simp))

@[simp] private theorem op_not (v : Valuation) (b : Bool) :
    apply v "not" (wireName "not") .bool [.bool b] = some (.bool !b) := rfl
@[simp] private theorem op_imp (v : Valuation) (b c : Bool) :
    apply v "implies" (wireName "=>") .bool [.bool b,.bool c] = some (.bool (!b || c)) := rfl
@[simp] private theorem op_or2 (v : Valuation) (x y : Bool) :
    apply v "or" (wireName "or") .bool [.bool x,.bool y] = some (.bool (x || y)) := by
  simp [apply,Value.asBool,List.mapM_cons]
@[simp] private theorem op_and2 (v : Valuation) (x y : Bool) :
    apply v "and" (wireName "and") .bool [.bool x,.bool y] = some (.bool (x && y)) := by
  simp [apply,Value.asBool,List.mapM_cons]
@[simp] private theorem op_and3 (v : Valuation) (x y z : Bool) :
    apply v "and" (wireName "and") .bool [.bool x,.bool y,.bool z] = some (.bool (x && y && z)) := by
  simp [apply,Value.asBool,List.mapM_cons,Bool.and_assoc]
@[simp] private theorem op_and4 (v : Valuation) (w x y z : Bool) :
    apply v "and" (wireName "and") .bool [.bool w,.bool x,.bool y,.bool z] = some (.bool (w && x && y && z)) := by
  simp [apply,Value.asBool,List.mapM_cons,Bool.and_assoc]
@[simp] private theorem op_Store (v : Valuation)  :
    apply v "constructor" (wireName "Store") eventType [] = some (.eventType .store) := by
  simp (config := { decide := true }) [apply]
@[simp] private theorem op_Load (v : Valuation)  :
    apply v "constructor" (wireName "Load") eventType [] = some (.eventType .load) := by
  simp (config := { decide := true }) [apply]
@[simp] private theorem op_RMW (v : Valuation)  :
    apply v "constructor" (wireName "RMW") eventType [] = some (.eventType .rmw) := by
  simp (config := { decide := true }) [apply]

@[simp] private theorem op_event (v : Valuation) (i : Event) :
    apply v "constructor" (wireName (PointerSupport.eventName i.val)) event [] = some (.event i.val) := by
  simp [apply,PointerSupport.Semantics.eventIdExact i.val i.isLt]

@[simp] private theorem op_eventNat (v : Valuation) (i : Nat) (hi : i < 6) :
    apply v "constructor" (wireName (PointerSupport.eventName i)) event [] = some (.event i) :=
  op_event v ⟨i,hi⟩

private theorem guard_eval (v : Valuation) (a : MemoryAssertions.Capture) (i : Event) :
    evalTree v a 40 (guardClause i) =
      some (.bool (decide (v.act i.val = PointerSupport.Semantics.active v.pnvi i))) := by
  fin_cases i <;>
    simp (disch := decide) [evalTreeWith,guardClause,ev,guard,guardTerm,eq,b,app,ua,ctor,PointerSupport.Semantics.active,
      PointerSupport.Semantics.Valuation.decision,Branch.Row.ofIndex,List.mapM_cons]

private theorem type_eval (v : Valuation) (a : MemoryAssertions.Capture) (i : Event) :
    evalTree v a 40 (typeClause i) = some (.bool (decide (v.ty i.val = typeAt i))) := by
  fin_cases i <;>
    simp (config := { decide := true }) (disch := decide) [evalTreeWith,typeClause,typeAt,ev,etype,eq,b,app,ua,ctor,List.mapM_cons]

private theorem rval_eval (v : Valuation) (a : MemoryAssertions.Capture) (r : Read) :
    evalTree v a 40 (valueClause r) =
      some (.bool (decide (v.rval (readEvent r).val = LoadedTy.int (primitive v r)))) := by
  simp [evalTreeWith,valueClause,ev,rval,eq,b,app,ua,ctor,List.mapM_cons,primitive,LoadedTy.int]
  exact decide_eq_decide.mpr Iff.rfl

private def valueTree (arr : AstSort) (r : Read) :=
  valueCondition arr (ev (readEvent r)) (ua ptr (readPtrName r))

private theorem op_andSlot (v : Valuation) (w x z : Bool) (q : Value) :
    apply v "and" (wireName "and") .bool [.bool w,.bool x,q,.bool z] =
      (fun y => .bool (w && x && y && z)) <$> q.asBool := by
  cases q <;> simp [apply,Value.asBool,List.mapM_cons,Bool.and_assoc]

set_option maxHeartbeats 600000 in
private theorem context_eval (v : Valuation) (a : MemoryAssertions.Capture) (r : Read) (x : Tree) :
    evalTree v a 40 (formulaWith (ev (readEvent r)) x) = (do
      let q ← evalTreeWith (apply v) a 38 x
      let bit ← q.asBool
      let i := (readEvent r).val
      let j := (v.inverse i).val
      return .bool (!v.act i || ((decide (v.ty j = .store) || decide (v.ty j = .rmw)) &&
        v.pnvi.location.sameLoc i j && bit && v.act j))) := by
  simp [formulaWith,source,guard,etype,ev,eq,andT,orT,b,ua,ctor,app,evalTreeWith,List.mapM_cons]
  generalize evalTreeWith (apply v) a 38 x = q
  cases q with
  | none => rfl
  | some q =>
    simp [op_andSlot]
    cases q.asBool <;> simp

set_option maxHeartbeats 3500000 in
private theorem value_eval (v : Valuation) (a : MemoryAssertions.Capture) (arr : AstSort) (r : Read)
    (w x : Loaded) (hw : v.write.wval (src v r).val = LoadedTy.int w)
    (hx : v.rval (readEvent r).val = LoadedTy.int x) :
    evalTree v a 38 (valueTree arr r) = some (.bool (match w with
      | .specified _ => decide (x = w)
      | .unspecified _ => x.isSpecified && decide (v.guard.int (wireName minName) ≤ v.guard.field x) &&
          decide (v.guard.field x ≤ v.guard.int (wireName maxName)))) := by
  have hw' : v.write.wval (v.inverse (readEvent r).val).val = LoadedTy.int w := hw
  cases w <;> simp [valueTree,valueCondition,source,ev,rval,asArray,asInt,asBase,isBase,loadedTest,acc,
    ctor,ua,ite,eq,andT,orT,b,app,evalTreeWith,List.mapM_cons,hw',hx,LoadedTy.int,
    Selectors.getBase,Selectors.getIntPayload,Selectors.getArray,Selectors.getPtrPayload,Loaded.isSpecified]

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {c : Capture}
  {l : Linked s m c} {loc : SameLocation.Capture} {p : PointerSupport.Capture}
  {w : WritePayload.Capture} {bnd : TargetBounds.Capture}

theorem scalarReadCheckProof (rf : Attributed l) (v : Valuation) (r : Read) (source : Event)
    (witness : BaseWitness.Witness Branch.Rows) (active : Event → Bool)
    (h : ScalarReadSpecializes v r source witness active) :
    evalTerm v c "rf" (readEvent r) = some (.bool true) ↔
      witness.checkRead active (readEvent r) = true := by
  rw [term_eval v c "rf" (readEvent r) _ (rf.exactTerms.2.2 r).2]
  change (evalTree v c.ast 40 (formulaWith (ev (readEvent r)) (valueTree rf.array r)) = _) ↔ _
  rw [context_eval]
  unfold BaseWitness.Witness.checkRead
  rw [h.readKind, h.readActive]
  simp only [Bool.and_self, ite_true]
  have ha : v.act (readEvent r).val = true := h.readGuard.trans h.readActive
  have hi : v.inverse (readEvent r).val = source := h.inverse
  by_cases kind : typeAt source = .store
  · obtain ⟨x, hx, hspec, hrange, hout⟩ := h.operands
    obtain ⟨y, hy, hunspec, heq⟩ := hout kind
    have val := value_eval v c.ast rf.array r y x (h.inverse.symm ▸ hy) hx
    change evalTreeWith (apply v) c.ast 38 (valueTree rf.array r) = _ at val
    rw [val, h.selector]
    unfold BaseWitness.ValueFacts.check
    rw [hunspec, hspec, hrange, h.sourceKind]
    cases y <;> simp_all [Loaded.isSpecified, Value.asBool, Bool.and_assoc, h.sourceType,
      h.location, h.sourceGuard]
  · have load : typeAt source = .load := by
      unfold typeAt at *
      split at * <;> simp_all
    rw [h.selector, h.sourceKind]
    generalize evalTreeWith (apply v) c.ast 38 (valueTree rf.array r) = q
    cases q with
    | none => simp [kind]
    | some q =>
      cases b : q.asBool <;> simp [b, ha, hi, h.sourceType, load]

theorem guard_clause_proof (c : Capture) (v : Valuation) (i : Event)
    (shape : checkTerm c "guard" i (guardClause i) = true)
    (sat : evalTerm v c "guard" i = some (.bool true)) :
    v.act i.val = PointerSupport.Semantics.active v.pnvi i := by
  have h := (term_eval v c "guard" i _ shape).symm.trans sat
  simpa [guard_eval] using h

theorem checked_guards (rf : Attributed l) (v : Valuation) (sat : Holds v c) (i : Event) :
    v.act i.val = PointerSupport.Semantics.active v.pnvi i :=
  guard_clause_proof c v i (rf.exactTerms.2.1 i).1 (sat.1 i).1

theorem checked_types (rf : Attributed l) (v : Valuation) (sat : Holds v c) (i : Event) :
    v.ty i.val = typeAt i := by
  have h := (term_eval v c "type" i _ (rf.exactTerms.2.1 i).2).symm.trans (sat.1 i).2
  simpa [type_eval] using h

theorem read_value_clause_proof (c : Capture) (v : Valuation) (r : Read)
    (shape : checkTerm c "rval" (readEvent r) (valueClause r) = true)
    (sat : evalTerm v c "rval" (readEvent r) = some (.bool true)) :
    v.rval (readEvent r).val = LoadedTy.int (primitive v r) := by
  have h := (term_eval v c "rval" (readEvent r) _ shape).symm.trans sat
  simpa [rval_eval] using h

private theorem checked_read (rf : Attributed l) (v : Valuation) (sat : Holds v c) (r : Read) :
    v.rval (readEvent r).val = LoadedTy.int (primitive v r) :=
  read_value_clause_proof c v r (rf.exactTerms.2.2 r).1 (sat.2 r).1

private theorem read_active (v : Valuation) (r : Read) :
    PointerSupport.Semantics.active v.pnvi (readEvent r) = true := by
  fin_cases r <;> rfl

private theorem store_cases (i : Event) (ty : typeAt i = .store) :
    i.val = 0 ∨ ∃ j : WritePayload.Semantics.Ordinary, i = WritePayload.Semantics.row j := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr ⟨0,rfl⟩
  · cases ty
  · exact Or.inr ⟨1,rfl⟩
  · exact Or.inr ⟨2,rfl⟩
  · cases ty

private theorem checked_rf (rf : Attributed l) (v : Valuation) (sat : Holds v c) (r : Read) :
    v.ty (src v r).val = .store ∧ PointerSupport.Semantics.active v.pnvi (src v r) = true ∧
    v.pnvi.location.sameLoc (readEvent r).val (src v r).val = true ∧
    evalTreeWith (apply v) c.ast 38 (valueTree rf.array r) = some (.bool true) := by
  have h := (term_eval v c "rf" (readEvent r) _ (rf.exactTerms.2.2 r).2).symm.trans (sat.2 r).2
  change evalTree v c.ast 40 (formulaWith (ev (readEvent r)) (valueTree rf.array r)) = _ at h
  rw [context_eval] at h
  generalize e : evalTreeWith (apply v) c.ast 38 (valueTree rf.array r) = q at h ⊢
  cases q with
  | none => simp at h
  | some q =>
    cases q <;> simp [Value.asBool,checked_guards rf v sat (readEvent r),read_active v r] at h
    rename_i bit
    obtain ⟨⟨⟨domain,loc⟩,payload⟩,act⟩ := h
    have ht := checked_types rf v sat (src v r)
    have st : v.ty (src v r).val = .store := by
      rcases domain with ok | bad
      · exact ok
      · change v.ty (src v r).val = .rmw at bad
        rw [ht] at bad
        unfold typeAt at bad
        split at bad <;> contradiction
    exact ⟨st, (checked_guards rf v sat (src v r)).symm.trans act, loc, by simp [payload]⟩

private theorem pointer_read (v : Valuation) (r : Read) :
    v.pnvi.pointer (wireName (readPtrName r)) = PointerSupport.Semantics.rowPtr v.pnvi (readEvent r) := by
  fin_cases r <;> rfl

theorem consequencesProof (rf : Attributed l) (ptrs : PointerSupport.Semantics.Attributed s m loc p)
    (writes : WritePayload.Semantics.Attributed k.shape m p w) (target : TargetBounds.Linked s m bnd)
    (v : Valuation) (sat : Holds v c) (pointerSat : PointerSupport.Semantics.Holds v.pnvi p)
    (writeSat : WritePayload.Semantics.Holds v.write w) (setup : TargetBounds.Holds bnd v.guard) (r : Read) :
    ReadResult v r := by
  obtain ⟨st,act,sl,vl⟩ := checked_rf rf v sat r
  have observe (i : Event) (h : PointerSupport.Semantics.active v.pnvi i = true) :
      GuardBinding.Semantics.Activity.observed k v.guard i = some (.bool true) :=
    h ▸ PointerSupport.Semantics.observedActive s v.pnvi i
  have hr := (ptrs.footprint v.pnvi pointerSat (readEvent r) (observe _ (read_active v r))).1
  have hs := (ptrs.footprint v.pnvi pointerSat (src v r) (observe _ act)).1
  have off : offset v r = 0 := by
    rw [offset,pointer_read,← ptrs.baseOperand v.pnvi pointerSat (readEvent r),hr,hs,Int.sub_self]
  have read := checked_read rf v sat r
  refine ⟨st,act,sl,off,read,?_⟩
  have ty : typeAt (src v r) = .store := (checked_types rf v sat _).symm.trans st
  rcases store_cases (src v r) ty with zero | ⟨i,eqi⟩
  · have ww := writes.initial v.write writeSat.2.1
    have hw : v.write.wval (src v r).val = LoadedTy.int (.unspecified WritePayload.Semantics.signedInt) := by
      simpa [zero] using ww
    have h := (value_eval v c.ast rf.array r _ _ hw read).symm.trans vl
    have bounds := (target.forces v.guard setup).1
    rw [target.minShape,target.maxShape] at bounds
    refine .inl ⟨zero,?_⟩
    cases e : primitive v r with
    | unspecified ty => simp [e,Loaded.isSpecified] at h
    | specified z =>
      refine ⟨z,rfl,?_⟩
      simpa [e,Loaded.isSpecified,GuardBinding.Semantics.Valuation.field,bounds.1,bounds.2] using h
  · have a : WritePayload.Semantics.active v.write i = true := by
      simpa [eqi,WritePayload.Semantics.active] using act
    have ww := writes.activeWrite target v.write writeSat setup i a
    have row : (WritePayload.Semantics.row i).val = (WritePayload.Semantics.store i).aid := by
      fin_cases i <;> rfl
    have hw : v.write.wval (src v r).val = LoadedTy.int (.specified (literal i)) := by
      simpa [eqi,literal,row] using ww
    have h := (value_eval v c.ast rf.array r _ _ hw read).symm.trans vl
    exact .inr ⟨i,eqi,by simpa using h⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics
