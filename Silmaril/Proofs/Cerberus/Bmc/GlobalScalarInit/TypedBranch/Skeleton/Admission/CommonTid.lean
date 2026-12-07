module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid
open ExactRf (eq app ua ctor event)
open ExactRf.Semantics (Value evalWith evalTreeWith evalMatchedWith)
open GuardBinding.Semantics.Decision (wireName)

private theorem literalAt_sound (c : MemoryAssertions.Capture) (i : Nat) (z : Int)
    (h : literalAt c i = some z) : c.terms[i]? = some (.int z) := by
  unfold literalAt at h
  split at h
  · next v ev => rw [ev, Option.some.inj h]
  · contradiction

private theorem eventEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (k : Nat) :
    evalTreeWith (algebra x) c (k+1) (CatSource.ev a.val) = some (.event a.val) := by
  have ev : PointerSupport.Semantics.eventId (wireName (PointerSupport.eventName a.val)) = some a.val := by
    decide +revert
  simp only [CatSource.ev, ctor, evalTreeWith, List.mapM_nil, pure_bind]
  have sort : sortIs event event = true := by decide
  simp [algebra, sort, ev]

private theorem labelEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) :
    evalTreeWith (algebra x) c 55 (Race.tid a.val) = some (.int (x.threadLabel a)) := by
  simp only [Race.tid, CatSource.clock, ua, app, evalTreeWith, List.mapM_cons, List.mapM_nil, eventEval,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  unfold algebra
  change (do let i ← eventOf a.val; some (Value.int (x.threadLabel i))) = _
  have known : eventOf a.val = some a := by simp [eventOf, a.isLt]
  rw [known]
  rfl

private theorem templateEval (x : Extension) (c : MemoryAssertions.Capture) (a : V) (i : Nat)
    (literal : c.terms[i]? = some (.int (x.threadLabel a))) :
    evalTreeWith (algebra x) c 56 (tree a i) = some (.bool true) := by
  have lit : evalWith (algebra x) c 55 i = some (.int (x.threadLabel a)) := by
    rw [evalWith]
    simp only [literal, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp only [tree, eq, ExactRf.b, app, evalTreeWith, List.mapM_cons, List.mapM_nil, labelEval, lit,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [algebra, sortIs]

theorem attachedOfBuild {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : V → Int) (s : ClockJoint.Slice)
    (link : indexed s = true) (source : checkSource s x = true) : Attached s (Mo.withClocks x clock) := by
  refine ⟨link, fun r hr => ?_⟩
  have one := List.all_eq_true.mp source r hr
  simp only [beq_iff_eq, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
  obtain ⟨a, _, i, _, z, entry, h⟩ := one
  have bits := Bool.and_eq_true_iff.mp h
  have lit := literalAt_sound _ _ _ entry
  rw [beq_iff_eq.mp bits.1] at lit
  apply ClockJoint.eval_preserved_of_build built clock _ _ _ _
  exact (evalMatchedWith _ _ _ _ _ bits.2).trans (templateEval x s.cat.rf.ast a i lit)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid
