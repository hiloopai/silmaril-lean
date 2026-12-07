module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder

open ExactRf (eq ctor ua event app)
open ExactRf.Semantics (Value evalWith evalTreeWith evalMatchedWith)
open GuardBinding.Semantics.Decision (wireName)

private theorem eventEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+1) (CatSource.ev a.val) = some (.event a.val) := by
  have ev : PointerSupport.Semantics.eventId (wireName (PointerSupport.eventName a.val)) = some a.val := by
    decide +revert
  simp only [CatSource.ev, ctor, evalTreeWith, List.mapM_nil, pure_bind]
  have sort : sortIs event event = true := by decide
  simp [algebra, sort, ev]

private theorem eventOf_val (a : V) : eventOf a.val = some a := by
  simp [eventOf, a.isLt]

private theorem atomEval (x : Extension) (c : MemoryAssertions.Capture) (key : String) (a b : V) :
    evalTreeWith (algebra x) c 55 (atom key a b) = some (.bool (cell x key a b)) := by
  by_cases h : key == "po"
  · simp only [atom, cell, h, ite_true, CatSource.po, CatSource.rel, ua, app, evalTreeWith,
      List.mapM_cons, List.mapM_nil, eventEval, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    unfold algebra
    change (do let i ← eventOf a.val; let j ← eventOf b.val; some (Value.bool (x.po i j))) = _
    rw [eventOf_val, eventOf_val]
    rfl
  · have rel : atom key a b = CatSource.rel "asw!151" a.val b.val := by simp [atom, h]
    have value : cell x key a b = x.asw a b := by simp [cell, h]
    rw [rel, value]
    simp only [CatSource.rel, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil, eventEval,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    unfold algebra
    change (do let i ← eventOf a.val; let j ← eventOf b.val; some (Value.bool (x.asw i j))) = _
    rw [eventOf_val, eventOf_val]
    rfl

private theorem literalEval (x : Extension) (c : MemoryAssertions.Capture) (bit : Bool) :
    evalTreeWith (algebra x) c 55 (CatSource.bool bit) = some (.bool bit) := by cases bit <;> rfl

private theorem equation (x : Extension) (c : MemoryAssertions.Capture) (key : String) (a b : V) :
    evalTreeWith (algebra x) c 56 (tree key a b (cell x key a b)) = some (.bool true) := by
  simp [tree, eq, ExactRf.b, app, evalTreeWith, atomEval, literalEval, algebra, sortIs]

private theorem rhsTyped (c : CatSource.Capture) (r : CatSource.Entry) (a b : V) (bit : Bool)
    (read : rhs c r a b = some bit) : ExactRf.matchesTree c.rf.ast 56 r.term (tree r.key a b bit) = true := by
  unfold rhs at read
  split at read
  · have h : true = bit := Option.some.inj read
    subst bit
    assumption
  · split at read
    · have h : false = bit := Option.some.inj read
      subst bit
      assumption
    · contradiction

theorem proofOfSource (c : CatSource.Capture) (x : Extension) (clock : V → Int) (source : checkSource c x = true) :
    Holds c (Mo.withClocks x clock) := by
  intro r hr
  have one := List.all_eq_true.mp source r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨⟨a,b⟩, _, h⟩ := one
  have typed := rhsTyped c r a b (cell x r.key a b) h
  exact (evalMatchedWith _ _ _ _ _ typed).trans (equation (Mo.withClocks x clock) c.rf.ast r.key a b)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder
