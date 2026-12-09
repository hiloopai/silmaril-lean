module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Complete.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint

open Cat
open ExactRf.Semantics (Value evalWith)
open GuardBinding.Semantics.Decision (wireName)

private theorem noClock {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) : ∀ a, x.coClock a = none := by
  unfold build at built
  cases b : (Cached.evalBindings η RC11.program).toOption with
  | none => simp [b] at built
  | some bs =>
    cases sb : bs.lookup (.ordinary "sb") with
    | none => simp [b, sb] at built
    | some m =>
      by_cases cut : emptyScFence η = true
      · simp [b, sb, cut] at built
        cases built
        intro a
        rfl
      · simp [b, cut] at built

private theorem algebraExt (x : Extension) (clock : V → Int) (unset : ∀ a, x.coClock a = none)
    (op nm : String) (s : MemoryAssertions.AstSort) (args : List Value) (v : Value)
    (value : algebra x op nm s args = some v) : algebra (Mo.withClocks x clock) op nm s args = some v := by
  unfold algebra at value ⊢
  split at value <;> try exact value
  rename_i i _ _
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value ⊢
  obtain ⟨a, ha, hv⟩ := value
  refine ⟨a, ha, ?_⟩
  repeat' (split at hv <;> simp_all (config := {decide := true}) [Mo.withClocks, Option.pure_def])

private theorem mapExt (f g : Nat → Option Value)
    (ext : ∀ i v, f i = some v → g i = some v) (is : List Nat) (vs : List Value)
    (value : is.mapM f = some vs) : is.mapM g = some vs := by
  induction is generalizing vs with
  | nil => exact value
  | cons i is ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at value ⊢
    obtain ⟨v, hv, rest, hr, rfl⟩ := value
    exact ⟨v, ext i v hv, rest, ih rest hr, rfl⟩

theorem preservesEval (x : Extension) (clock : V → Int) (unset : ∀ a, x.coClock a = none)
    (c : MemoryAssertions.Capture) (fuel term : Nat) (v : Value)
    (value : evalWith (algebra x) c fuel term = some v) :
    evalWith (algebra (Mo.withClocks x clock)) c fuel term = some v := by
  induction fuel generalizing term v with
  | zero => simp [evalWith] at value
  | succ fuel ih =>
    rw [evalWith] at value ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at value ⊢
    obtain ⟨node, hn, value⟩ := value
    refine ⟨node, hn, ?_⟩
    cases node with
    | int z => exact value
    | app d args =>
      simp only [Option.bind_eq_some_iff] at value ⊢
      obtain ⟨decl, hd, sort, hs, value⟩ := value
      refine ⟨decl, hd, sort, hs, ?_⟩
      by_cases h : decl.op == "is"
      · simp only [h, ite_true, Option.bind_eq_some_iff] at value ⊢
        obtain ⟨name, hm, vs, hv, result⟩ := value
        exact ⟨name, hm, vs, mapExt _ _ ih args vs hv, algebraExt x clock unset _ _ _ _ _ result⟩
      · simp only [h] at value ⊢
        change (args.mapM (evalWith (algebra x) c fuel)).bind (algebra x decl.op decl.name sort) = some v at value
        change (args.mapM (evalWith (algebra (Mo.withClocks x clock)) c fuel)).bind
          (algebra (Mo.withClocks x clock) decl.op decl.name sort) = some v
        simp only [Option.bind_eq_some_iff] at value ⊢
        obtain ⟨vs, hv, result⟩ := value
        exact ⟨vs, mapExt _ _ ih args vs hv, algebraExt x clock unset _ _ _ _ _ result⟩

theorem evalOfBuild {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : V → Int) (c : MemoryAssertions.Capture) (fuel term : Nat) (v : Value)
    (value : evalWith (algebra x) c fuel term = some v) :
    evalWith (algebra (Mo.withClocks x clock)) c fuel term = some v :=
  preservesEval x clock (noClock built) c fuel term v value

theorem jointSource {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (clock : Fin n → Int) (s : Slices)
    (ok : check η e inv x clock s = true) : Holds s (Mo.withClocks x (clock ∘ e)) := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ordinary, selector⟩, sb⟩, leaves⟩, hb⟩, inputs⟩, _rank⟩, fr⟩, mo⟩, reads⟩, order⟩,
    psc⟩, fence⟩, co⟩, clocks⟩ := ok
  let transport := fun c r => evalOfBuild built (clock ∘ e) c 56 r (.bool true)
  exact {
    ordinary := fun r hr => transport _ _ (holds_of_source built source (selector_of_check selector)
      s.verdict.cat s.verdict.queue ordinary (sbRfLeaves_of_check sb) (remainingLeaves_of_check leaves) r hr)
    hb := fun r hr => transport _ _ (Hb.holds_of_build built inputs s.verdict.cat s.verdict.queue hb r hr)
    fr := fun r hr => transport _ _ (Fr.holds_of_build built selector s.verdict.cat s.verdict.queue fr reads r hr)
    mo := Mo.holds_of_build built clock order s.verdict.cat s.verdict.queue mo reads
    sbOther := fun r hr key => transport _ _ (PscDependencies.sb_other_loc_of_build built s.psc.cat s.psc.queue psc r hr key)
    scb := fun r hr key => transport _ _ (PscDependencies.scb_of_build built s.psc.cat s.psc.queue psc r hr key)
    fence := fun r hr => transport _ _ (PscFenceDependencies.holds_of_build built s.fence.cat s.fence.queue fence r hr)
    common := CommonCo.holds_of_check x (clock ∘ e) clocks s.common.cat s.common.queue co }

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint
