module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics

open GuardBinding.Semantics
open GuardBinding.Semantics.Decision (wireName)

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

theorem foldMatchedProof {α : Type} (num : Int → α) (app : Algebra α) (c : MemoryAssertions.Capture) :
    ∀ fuel i p, matchTree c fuel i p = true →
      evalWith num app c fuel i = evalPatternWith num app fuel p := by
  intro fuel
  induction fuel with
  | zero => simp [matchTree]
  | succ fuel ih =>
    intro i p h
    cases p with
    | numeral z =>
      cases e : c.terms[i]? with
      | none => simp [matchTree,e] at h
      | some n => cases n <;> simp_all [matchTree,evalWith,evalPatternWith]
    | app op name s params ps =>
      cases e : c.terms[i]? with
      | none => simp [matchTree,MemoryAssertions.Capture.app,e] at h
      | some n =>
        cases n with
        | int z => simp [matchTree,MemoryAssertions.Capture.app,e] at h
        | app d args =>
          cases hd : c.decls[d]? with
          | none => simp [matchTree,MemoryAssertions.Capture.app,e,hd] at h
          | some decl =>
            have happ : c.app i = some (decl,args) := by simp [MemoryAssertions.Capture.app,e,hd]
            simp only [matchTree, happ, Option.any, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            rcases h with ⟨⟨⟨⟨⟨⟨hop,hname⟩,hs⟩,_⟩,_⟩,hl⟩,hargs⟩
            have ea := map_eval (evalWith num app c fuel) (evalPatternWith num app fuel) args ps hl
              (fun a b hab => ih a b ((List.all_eq_true.mp hargs) _ hab))
            simp [evalWith,e,hd,hs,evalPatternWith,hop,hname,ea]

private theorem exact_eval (v : Valuation) (c : PointerSupport.Capture)
    (tm : Option Nat) (p : Option Pattern) (h : exact c tm p = true) :
    evalTerm v c tm = p.bind (evalPattern v 10) := by
  cases tm <;> cases p <;> simp_all [exact,evalTerm,Option.any]
  exact foldMatchedProof Value.int (applyDecl v) c.ast _ _ _ h

private def rowPtr (v : Valuation) (i : Fin Branch.Rows) : Pointer :=
  match i.val with
  | 0 => ⟨1,v.base⟩
  | 1 => v.pointer (wireName "_509_511!72")
  | 2 => v.pointer (wireName "_501_518!79")
  | 3 => v.pointer (wireName "_502_546!107")
  | 4 => v.pointer (wireName "_504_558!119")
  | _ => v.pointer (wireName "_506_570!131")

private def aliasPtr (v : Valuation) : Pointer := v.pointer (wireName "?_483!71")

@[simp] private theorem ptr_not_bool : ptr ≠ .bool := by simp [ptr,datatype]
@[simp] private theorem addr_not_bool : addr ≠ .bool := by simp [addr,datatype]
@[simp] private theorem vint_not_bool : vint ≠ .bool := by simp [vint,datatype]
@[simp] private theorem addr_not_ptr : addr ≠ ptr := by
  simpa [addr,ptr,datatype] using (show wireName "Addr_PNVI" ≠ wireName "Ptr_PNVI" from by decide)
@[simp] private theorem vint_not_ptr : vint ≠ ptr := by
  simpa [vint,ptr,datatype] using (show wireName "Loaded_Int" ≠ wireName "Ptr_PNVI" from by decide)
@[simp] private theorem vint_not_addr : vint ≠ addr := by
  simpa [vint,addr,datatype] using (show wireName "Loaded_Int" ≠ wireName "Addr_PNVI" from by decide)

private theorem eventId_on (i : Fin Branch.Rows) :
    eventId (wireName (eventName i.val)) = some i.val := by
  fin_cases i <;> simp [eventId,List.find?,eventName] <;> decide

@[simp] theorem eventIdExactProof (i : Nat) (h : i < 6) :
    eventId (wireName (eventName i)) = some i :=
  eventId_on ⟨i,h⟩

set_option maxHeartbeats 600000 in
private theorem queued_eval (v : Valuation) (i : Fin Branch.Rows) :
    (producer i.val true).bind (evalPattern v 10) = some (.bool (match i.val with
      | 0 => decide (aliasPtr v = rowPtr v 1)
      | 1 => decide (rowPtr v 1 = rowPtr v 0)
      | 3 => !v.decision || (decide (rowPtr v 3 = aliasPtr v) &&
          decide (v.guard.loaded (wireName "_503_547!108") = .specified 23))
      | 4 => v.decision || (decide (rowPtr v 4 = aliasPtr v) &&
          decide (v.guard.loaded (wireName "_505_559!120") = .specified 31))
      | _ => decide (rowPtr v i = aliasPtr v))) := by
  fin_cases i <;>
    simp (config := { decide := true }) [producer,pointer,arm,eq,notP,decision,globalAlias,origin,
      symbolicBase,ua,ctor,evalPattern,evalPatternWith,List.mapM_cons,applyDecl,rowPtr,aliasPtr,Valuation.base,
      Valuation.decision] <;> rfl

set_option maxHeartbeats 1000000 in
private theorem span_eval (v : Valuation) (i : Fin Branch.Rows) (maximal : Bool) :
    (spanEquation maximal i.val).bind (evalPattern v 10) = some (.bool (if maximal then
      decide (v.location.maxIndex i.val = (rowPtr v i).index + 3) else
      decide (v.location.baseIndex i.val = (rowPtr v i).index))) := by
  cases maximal <;> fin_cases i <;>
    simp (config := { decide := true }) [spanEquation,pointer,addrOf,PointerSupport.index,eventTerm,
      eq,ua,ctor,origin,symbolicBase,evalPattern,evalPatternWith,List.mapM_cons,applyDecl,rowPtr,
      Valuation.base]

private theorem active_ptr (v : Valuation) (c : PointerSupport.Capture) (terms : ExactTerms c)
    (sat : Holds v c) (i : Fin Branch.Rows) (h : active v i = true) : rowPtr v i = ⟨1,v.base⟩ := by
  have eqs (j : Fin Branch.Rows) := (exact_eval v c _ _ (terms j).1).symm.trans (sat j).1
  have b0 := eqs 0
  have b1 := eqs 1
  rw [queued_eval] at b0 b1
  have first : rowPtr v 1 = ⟨1,v.base⟩ := by simpa [rowPtr] using b1
  have global : aliasPtr v = ⟨1,v.base⟩ := by simpa [first] using b0
  have hi := eqs i
  rw [queued_eval] at hi
  fin_cases i
  · rfl
  · exact first
  · simpa [global] using hi
  · have chosen : v.decision = true := h
    have e : rowPtr v 3 = aliasPtr v ∧ v.guard.loaded (wireName "_503_547!108") = .specified 23 := by
      simpa [chosen] using hi
    exact e.1.trans global
  · have hn : !v.decision = true := h
    have chosen : v.decision = false := by simpa using hn
    have e : rowPtr v 4 = aliasPtr v ∧ v.guard.loaded (wireName "_505_559!120") = .specified 31 := by
      simpa [chosen] using hi
    exact e.1.trans global
  · simpa [global] using hi

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture}
  {loc : SameLocation.Capture} {c : PointerSupport.Capture}

theorem activityProof (s : Dependencies.StaticActivity k d g) (v : Valuation) (i : Fin Branch.Rows) :
    Activity.observed k v.guard i = some (.bool (active v i)) :=
  Activity.observedDecision s.activity s.decision.2.1 v.guard i

theorem footprintProof (l : Attributed s m loc c) (v : Valuation) (sat : Holds v c)
    (i : Fin Branch.Rows) (h : Activity.observed k v.guard i = some (.bool true)) :
    v.location.baseIndex i.val = v.base ∧ v.location.maxIndex i.val = v.base + 3 := by
  have a : active v i = true := by simpa [activityProof s v i] using h
  have p := active_ptr v c l.terms sat i a
  have hb := (exact_eval v c _ _ (l.terms i).2.1).symm.trans (sat i).2.1
  have hm := (exact_eval v c _ _ (l.terms i).2.2).symm.trans (sat i).2.2
  rw [span_eval] at hb hm
  exact ⟨by simpa [p] using hb, by simpa [p] using hm⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics
