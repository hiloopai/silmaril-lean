module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
meta import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics

open GuardBinding.Semantics.Decision (wireName)
open ExactRf (Tree app ua ctor eq andT orT event eventType guard etype source)
open ExactRf.Semantics (evalMatchedWith evalWith evalTreeWith Value)

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {r : ExactRf.Capture}
  {l : ExactRf.Linked s m r} {c : Capture}

private theorem rootEval (link : Linked l c) (v : Valuation) (tag : String) (i j : Nat)
    (mem : (tag,i,j) ∈ keys.flatMap (fun (k,ps) => ps.map fun (i,j) => (k,i,j)))
    (installed : isMap tag = false) :
    ∃ e ∈ c.entries, e.ends = (tag,i,j) ∧ e.slots.isSome = true ∧
      ∃ p, template c.rf.ast tag i j = some p ∧ eval v c e.term = evalTree v c p := by
  have hc := link.checked
  simp only [check, Bool.and_eq_true] at hc
  simp only [checkTrees, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, _⟩, hp⟩,_⟩, hall⟩,_⟩ := hc.2
  have hm := (List.isPerm_iff.mp hp).mem_iff.mpr mem
  obtain ⟨e, he, ends⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp hall e he
  rcases e with ⟨tag',i',j',slot,id⟩
  simp only [Entry.ends, Prod.mk.injEq] at ends
  obtain ⟨ht,hi,hj⟩ := ends
  subst tag' i' j'
  simp only [checkEntry, Bool.and_eq_true] at hc
  have hs : slot.isSome = true := by
    cases slot with
    | none => exact False.elim (by simpa [installed] using hc.1)
    | some _ => rfl
  cases ht : template c.rf.ast tag i j with
  | none => simp [ht] at hc
  | some p =>
    refine ⟨⟨tag,i,j,slot,id⟩,he,rfl,hs,p,rfl,?_⟩
    have matched := hc.2
    simp only [ht, Option.any] at matched
    exact evalMatchedWith (apply v) c.rf.ast 40 id p matched

/-- The selected template is a consequence of evaluation of the entire actual
root, not a replacement assertion. -/
theorem root (link : Linked l c) (v : Valuation) (h : Holds v c)
    (tag : String) (i j : Nat)
    (mem : (tag,i,j) ∈ keys.flatMap (fun (k,ps) => ps.map fun (i,j) => (k,i,j)))
    (installed : isMap tag = false) :
    ∃ p, template c.rf.ast tag i j = some p ∧ evalTree v c p = some (.bool true) := by
  obtain ⟨e, he, _, hs, p, hp, eq⟩ := rootEval link v tag i j mem installed
  exact ⟨p, hp, eq.symm.trans (h e he hs)⟩

private theorem manifest {tag : String} {ps : List Pair} {i j : Nat}
    (hp : (tag,ps) ∈ keys) (p : (i,j) ∈ ps) :
    (tag,i,j) ∈ keys.flatMap (fun (k,xs) => xs.map fun (i,j) => (k,i,j)) :=
  List.mem_flatMap.mpr ⟨(tag,ps),hp,List.mem_map.mpr ⟨(i,j),p,rfl⟩⟩

private theorem literalZero {a : MemoryAssertions.Capture} {p : Tree} (v : Valuation)
    (hz : zeroRef a = some p) (n : Nat) : evalTreeWith (apply v) a (n+1) p = some (.int 0) := by
  unfold zeroRef at hz
  cases ht : (List.range a.terms.size).find? (isZero a) with
  | none => simp [ht] at hz
  | some j =>
    have hj : a.terms[j]? = some (.int 0) := by
      have h := List.find?_some ht
      unfold isZero at h
      split at h <;> simp_all
    have hp : p = .ref .int j := by simpa [ht, eq_comm] using hz
    subst p
    simp [evalTreeWith,evalWith,hj]

-- Normalize complete exact formulas before taking the required positive
-- constituent. Explicitly unfold the finite disjunction at all six pivots.
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem evalConstEvent (v : Valuation) (n : Nat) (bound : n < 6) :
    apply v "constructor" (wireName (PointerSupport.eventName n)) event [] = some (.event n) := by
  simp [apply,ExactRf.Semantics.apply,PointerSupport.Semantics.eventIdExact n bound]

private theorem evalType (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "etype!161") eventType [.event i] = some (.eventType (v.rf.ty i)) := rfl

private theorem evalGuard (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "guard!162") .bool [.event i] = some (.bool (v.rf.act i)) := rfl

private theorem evalRf (v : Valuation) (i : Nat) :
    apply v "uninterpreted" (wireName "rf_inv!155") event [.event i] = some (.event (v.rf.inverse i).val) := rfl

private theorem evalLoc (v : Valuation) (i j : Nat) :
    apply v "uninterpreted" (wireName "same_loc!154") .bool [.event i,.event j] =
      some (.bool (v.rf.pnvi.location.sameLoc i j)) := rfl

private theorem evalClocks (v : Valuation) (i : Nat) :
    (apply v "uninterpreted" (wireName "co_clk!153") .int [.event i] = some (.int (v.coClock i))) ∧
    (apply v "uninterpreted" (wireName "sb_rf!184") .int [.event i] = some (.int (v.sbRfClock i))) := ⟨rfl,rfl⟩

private theorem evalRelations (v : Valuation) (i j : Nat) :
    (apply v "uninterpreted" (wireName "po!152") .bool [.event i,.event j] = some (.bool (v.relation "po!152" i j))) ∧
    (apply v "uninterpreted" (wireName "sb!183") .bool [.event i,.event j] = some (.bool (v.relation "sb!183" i j))) ∧
    (apply v "uninterpreted" (wireName "hb!177") .bool [.event i,.event j] = some (.bool (v.relation "hb!177" i j))) ∧
    (apply v "uninterpreted" (wireName "sw!178") .bool [.event i,.event j] = some (.bool (v.relation "sw!178" i j))) ∧
    (apply v "uninterpreted" (wireName "mo!176") .bool [.event i,.event j] = some (.bool (v.relation "mo!176" i j))) ∧
    (apply v "uninterpreted" (wireName "fr!175") .bool [.event i,.event j] = some (.bool (v.relation "fr!175" i j))) ∧
    (apply v "uninterpreted" (wireName "eco!174") .bool [.event i,.event j] = some (.bool (v.relation "eco!174" i j))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem evalTypeCtors (v : Valuation) :
    (apply v "constructor" (wireName "Store") eventType [] = some (.eventType .store)) ∧
    (apply v "constructor" (wireName "Load") eventType [] = some (.eventType .load)) ∧
    (apply v "constructor" (wireName "RMW") eventType [] = some (.eventType .rmw)) := by
  simp (config := {decide := true}) [apply,ExactRf.Semantics.apply]
  simp [eventType,event,PointerSupport.event,PointerSupport.datatype]
  decide

private theorem evalTruth (v : Valuation) :
    (apply v "true" (wireName "true") .bool [] = some (.bool true)) ∧
    (apply v "false" (wireName "false") .bool [] = some (.bool false)) := ⟨rfl,rfl⟩

private theorem evalEq (v : Valuation) (a b : Value) :
    apply v "eq" (wireName "=") .bool [a,b] = some (.bool (decide (a = b))) := rfl
private theorem evalNot (v : Valuation) (a : Bool) :
    apply v "not" (wireName "not") .bool [.bool a] = some (.bool !a) := rfl
private theorem evalImp (v : Valuation) (a b : Bool) :
    apply v "implies" (wireName "=>") .bool [.bool a,.bool b] = some (.bool (!a || b)) := rfl
private theorem evalLt (v : Valuation) (a b : Int) :
    apply v "lt" (wireName "<") .bool [.int a,.int b] = some (.bool (decide (a < b))) := rfl
private theorem evalGt (v : Valuation) (a b : Int) :
    apply v "gt" (wireName ">") .bool [.int a,.int b] = some (.bool (decide (b < a))) := rfl

private theorem evalAnd (v : Valuation) (xs : List Value) :
    apply v "and" (wireName "and") .bool xs = (fun bs => Value.bool (bs.all id)) <$> xs.mapM Value.asBool := rfl
private theorem evalOr (v : Valuation) (xs : List Value) :
    apply v "or" (wireName "or") .bool xs = (fun bs => Value.bool (bs.any id)) <$> xs.mapM Value.asBool := rfl

private theorem bindSome {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

private theorem mapSome {α β : Type} (x : α) (f : α → β) :
    f <$> some x = some (f x) := rfl

local macro "cat_simp" h:ident : tactic => `(tactic|
  simp (disch := decide) only
    [CatSource.Semantics.evalTree, evalTreeWith, CatSource.ev, rel, clock, act, ExactRf.guard, etype, source,
     ctor, ua, ExactRf.app, ExactRf.b, ExactRf.eq, andT, orT, CatSource.bool, notT, implies, lt, typeTest, memoryKind, rfMap,
     coMap, loc, coClk, po, sb, hb, sw, hbExport, mo, fr, eco, sbRfClk, gated, union,
     compose, List.range_succ, List.range_zero, List.concat_eq_append, List.nil_append, List.cons_append,
     List.append_nil, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
     bindSome, Option.bind_some, Option.pure_def, mapSome, Option.map_some, Option.some.injEq,
     evalConstEvent, evalType, evalGuard, evalRf, evalLoc, evalClocks, evalRelations, evalTypeCtors,
     evalTruth, evalEq, evalNot, evalImp, evalLt, evalGt, evalAnd, evalOr, Value.asBool,
     Value.bool.injEq, Value.event.injEq, Value.eventType.injEq, Value.int.injEq,
     List.all_cons, List.all_nil, List.any_cons, List.any_nil, id, Bool.and_true, Bool.or_false,
     Bool.false_or, Bool.true_and, Bool.or_true, Bool.and_false, Bool.not_true, Bool.not_false,
     Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq, ite_true, ite_false] at $h:ident)

theorem po_sb (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ seqPairs) (ai : v.rf.act i = true) (aj : v.rf.act j = true) :
    v.relation "sb!183" i j = true := by
  have a := root ln v h "po" i j (manifest (by decide) p) rfl
  have b := root ln v h "sb" i j (manifest (by decide) p) rfl
  obtain ⟨x, hx, sx⟩ := a
  obtain ⟨y, hy, sy⟩ := b
  simp only [template,Option.some.injEq] at hx hy
  subst x y
  -- Natural indices are checked against the exact manifest, not source order.
  have cases : (i,j) = (1,2) ∨ (i,j) = (1,3) ∨ (i,j) = (1,4) ∨ (i,j) = (2,3) ∨
      (i,j) = (2,4) ∨ (i,j) = (3,5) ∨ (i,j) = (4,5) := by
    simpa only [seqPairs,List.mem_cons,List.not_mem_nil,or_false] using p
  rcases cases with q|q|q|q|q|q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j <;>
    cat_simp sx <;> cat_simp sy <;> simpa [sx,ai,aj] using sy

theorem hb_step (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ hbPairs) (ai : v.rf.act i = true) (aj : v.rf.act j = true)
    (edge : v.relation "sb!183" i j = true) : v.relation "hb!177" i j = true := by
  obtain ⟨x, hx, sat⟩ := root ln v h "hb" i j (manifest (by decide) p) rfl
  simp only [template, Option.some.injEq] at hx
  subst x
  have cases : (i,j) = (1,2) ∨ (i,j) = (1,3) ∨ (i,j) = (1,4) ∨ (i,j) = (3,5) ∨ (i,j) = (4,5) := by
    simpa only [hbPairs,List.mem_cons,List.not_mem_nil,or_false] using p
  rcases cases with q|q|q|q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j
  all_goals
    cat_simp sat
    simpa [ai,aj,edge] using sat

theorem coh_step (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ coherencePairs) (ai : v.rf.act i = true)
    (mid : Nat) (bound : mid < 6) (am : v.rf.act mid = true) (reach : v.relation "hb!177" i mid = true) (back : v.relation "eco!174" mid j = true) : False := by
  obtain ⟨x, hx, sat⟩ := root ln v h "coh" i j (manifest (by decide) p) rfl
  simp only [template, Option.some.injEq] at hx
  subst x
  have cases : (i,j) = (1,1) ∨ (i,j) = (3,3) ∨ (i,j) = (4,4) := by
    simpa only [coherencePairs,List.mem_cons,List.not_mem_nil,or_false] using p
  rcases cases with q|q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j
  all_goals
    cat_simp sat
    interval_cases mid <;> simp [ai,am,reach,back] at sat

theorem eco_step (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ ecoPairs) (ai : v.rf.act i = true) (aj : v.rf.act j = true)
    (edge : v.relation "mo!176" i j = true ∨ v.relation "fr!175" i j = true) : v.relation "eco!174" i j = true := by
  obtain ⟨x, hx, sat⟩ := root ln v h "eco" i j (manifest (by decide) p) rfl
  simp only [template, Option.some.injEq] at hx
  subst x
  have cases : (i,j) = (2,1) ∨ (i,j) = (5,3) ∨ (i,j) = (5,4) ∨ (i,j) = (3,1) ∨ (i,j) = (4,1) := by
    simpa only [ecoPairs,frPairs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] using p
  rcases cases with q|q|q|q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j
  all_goals
    cat_simp sat
    rcases edge with edge|edge <;> simpa [ai,aj,edge] using sat

theorem fr_step (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ frPairs) (ai : v.rf.act i = true) (aj : v.rf.act j = true)
    (mid : Nat) (bound : mid < 6) (am : v.rf.act mid = true) (rt : v.rf.ty i = .load) (readFrom : (v.rf.inverse i).val = mid) (order : v.relation "mo!176" mid j = true) : v.relation "fr!175" i j = true := by
  obtain ⟨x, hx, sat⟩ := root ln v h "fr" i j (manifest (by decide) p) rfl
  simp only [template, Option.some.injEq] at hx
  subst x
  have cases : (i,j) = (2,1) ∨ (i,j) = (5,3) ∨ (i,j) = (5,4) := by
    simpa only [frPairs,List.mem_cons,List.not_mem_nil,or_false] using p
  rcases cases with q|q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j
  all_goals
    cat_simp sat
    interval_cases mid <;> simpa [ai,aj,am,rt,readFrom,order] using sat

theorem mo_step (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ moPairs) (ai : v.rf.act i = true) (aj : v.rf.act j = true)
    (ti : v.rf.ty i = .store) (tj : v.rf.ty j = .store) (sl : v.rf.pnvi.location.sameLoc i j = true) (order : v.coClock i < v.coClock j) : v.relation "mo!176" i j = true := by
  obtain ⟨x, hx, sat⟩ := root ln v h "mo" i j (manifest (by decide) p) rfl
  simp only [template, Option.some.injEq] at hx
  subst x
  have cases : (i,j) = (0,1) ∨ (i,j) = (0,3) ∨ (i,j) = (0,4) ∨ (i,j) = (1,3) ∨ (i,j) = (1,4) ∨ (i,j) = (3,1) ∨ (i,j) = (4,1) := by
    simpa only [moPairs,List.mem_cons,List.not_mem_nil,or_false] using p
  rcases cases with q|q|q|q|q|q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j
  all_goals
    cat_simp sat
    simpa [ai,aj,ti,tj,sl,order] using sat

theorem apart_step (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ clockApartPairs) (ai : v.rf.act i = true) (aj : v.rf.act j = true)
    (sl : v.rf.pnvi.location.sameLoc i j = true) : v.coClock i ≠ v.coClock j := by
  obtain ⟨x, hx, sat⟩ := root ln v h "apart" i j (manifest (by decide) p) rfl
  simp only [template, Option.some.injEq] at hx
  subst x
  have cases : (i,j) = (1,3) ∨ (i,j) = (1,4) := by
    simpa only [clockApartPairs,List.mem_cons,List.not_mem_nil,or_false] using p
  rcases cases with q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j
  all_goals
    cat_simp sat
    simpa [ai,aj,sl] using sat

theorem sb_rf_step (ln : Linked l c) (v : Valuation) (h : Holds v c)
    (i j : Nat) (p : (i,j) ∈ forwardClockPairs) (ai : v.rf.act i = true) (aj : v.rf.act j = true)
    (edge : v.relation "sb!183" i j = true ∨ (v.rf.ty j = .load ∧ (v.rf.inverse j).val = i)) : v.sbRfClock i < v.sbRfClock j := by
  obtain ⟨x, hx, sat⟩ := root ln v h "sb_rf" i j (manifest (by decide) p) rfl
  simp only [template, Option.some.injEq] at hx
  subst x
  have cases : (i,j) = (2,3) ∨ (i,j) = (2,4) ∨ (i,j) = (3,2) ∨ (i,j) = (4,2) := by
    simpa only [forwardClockPairs,List.mem_cons,List.not_mem_nil,or_false] using p
  rcases cases with q|q|q|q <;> obtain ⟨ei,ej⟩ := Prod.mk.inj q <;> subst i j
  all_goals
    cat_simp sat
    rcases edge with edge|⟨ty,inv⟩ <;> simp_all

theorem initialClock (ln : Linked l c) (v : Valuation) (h : Holds v c) : v.coClock 0 = 0 := by
  obtain ⟨x,hx,sat⟩ := root ln v h "clock" 0 0 (by decide) rfl
  cases hz : zeroRef c.rf.ast with
  | none => simp [template,hz] at hx
  | some z =>
    have e : x = eq (coClk 0) z := by simpa [template,hz,eq_comm] using hx
    subst x
    have lit := literalZero v hz 38
    cat_simp sat
    rw [lit] at sat
    cat_simp sat
    exact sat

private theorem positiveOf (v : Valuation) (c : Capture) (i : Nat) (hi : i ≠ 0) (size : i < 6)
    (h : ∃ x, template c.rf.ast "clock" i i = some x ∧ evalTree v c x = some (.bool true)) :
    0 < v.coClock i := by
  obtain ⟨x,hx,sat⟩ := h
  cases hz : zeroRef c.rf.ast with
  | none => simp [template,hz] at hx
  | some z =>
    simp [template,hz,hi] at hx
    subst x
    have lit := literalZero v hz 38
    interval_cases i <;> cat_simp sat <;> rw [lit] at sat <;> cat_simp sat <;> exact sat

theorem positiveClock (ln : Linked l c) (v : Valuation) (h : Holds v c) (i : Nat)
    (hi : i = 1 ∨ i = 3 ∨ i = 4) : 0 < v.coClock i := by
  rcases hi with rfl|rfl|rfl
  · exact positiveOf v c 1 (by decide) (by decide) (root ln v h "clock" 1 1 (by decide) rfl)
  · exact positiveOf v c 3 (by decide) (by decide) (root ln v h "clock" 3 3 (by decide) rfl)
  · exact positiveOf v c 4 (by decide) (by decide) (root ln v h "clock" 4 4 (by decide) rfl)

theorem clockRootEval (ln : Linked l c) (v : Valuation) (i : Fin Branch.Rows) :
    ∃ e ∈ c.entries, e.ends = ("clock", i.val, i.val) ∧ e.slots.isSome = true ∧
      eval v c e.term = some (.bool (if i.val = 0 then decide (v.coClock i.val = 0)
        else decide (0 < v.coClock i.val))) := by
  have mem : (i.val,i.val) ∈ (List.range 6).map (fun j => (j,j)) :=
    List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  obtain ⟨e, he, ends, hs, p, hp, ev⟩ := rootEval ln v "clock" i.val i.val
    (manifest (by decide) mem) rfl
  refine ⟨e, he, ends, hs, ev.trans ?_⟩
  rcases i with ⟨i, hi⟩
  cases hz : zeroRef c.rf.ast with
  | none => simp [template, hz] at hp
  | some z =>
    have lit := literalZero v hz 38
    interval_cases i <;> simp [template, hz] at hp <;> subst p
    all_goals
      by_contra bad
      cat_simp bad
      rw [lit] at bad
      cat_simp bad
      simp at bad

theorem clockRootCheck (ln : Linked l c) (v : Valuation) {n : Nat}
    (e : Fin Branch.Rows ≃ Fin n) (w : BaseWitness.Witness n) (initial : Fin n → Bool)
    (i : Fin Branch.Rows) (hi : initial (e i) = decide (i.val = 0))
    (hw : w.clock (e i) = v.coClock i.val) :
    ∃ q ∈ c.entries, q.ends = ("clock", i.val, i.val) ∧ q.slots.isSome = true ∧
      (eval v c q.term = some (.bool true) ↔ w.checkClock initial (e i) = true) := by
  obtain ⟨q,hq,ends,slots,ev⟩ := clockRootEval ln v i
  refine ⟨q,hq,ends,slots,?_⟩
  rw [ev, BaseWitness.checkClock_iff, hi, hw]
  by_cases h : i.val = 0 <;> simp [h]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics
