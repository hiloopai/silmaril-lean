module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Lift.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Open.Prefix
public import Silmaril.Calculi.Forth.TypedInstitution.Premonoidal.Examples
public import Silmaril.Calculi.Forth.Typed.Examples.Effects

/-! One public sentence in a pure, a metered and a faulting interpreter. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Examples

open Typed.Examples Effects Elgot

/-- All three interpretations use the same private dictionary and public name map. -/
abbrev withHandler (rel : PrimSpec Cell Unit Nat) (policy : Typed.Open.Policy Cell Nat)
    (ok : Typed.Open.Preserves spec policy rel) : Model small OpenSystem.sig :=
  ⟨⟨⟨dialect.impl.sig, Nat, .ofMachine machine, rel⟩, spec, sig, policy, dict_typed, ok⟩, link⟩

abbrev metered := withHandler (Support.optional.spec meter) .safe (meter_agrees.preserves _)
abbrev faulting := withHandler (Effects.graph abort) abortPolicy abort_preserves

theorem pure_equation : linked.lift.Sat (OpenSystem.denotational Kind) equation :=
  (OpenSystem.satisfaction_iff _ _).mp ((linked.lift_iff _).mpr legal)

theorem pure_paths : linked.lift.Sat (OpenSystem.paths Kind) equation :=
  (OpenSystem.finite_paths_iff linked.lift (Typed.Open.graph_enabled _)
    (equation.expand small_expandable)).mpr ((linked.lift_iff equation).mpr legal)

private theorem visible :
    Denotation.code (.ofMachine machine) Denotation.request [.lit (.inr 7)] ⟨[.inl true], ()⟩ ≠
      Denotation.code (.ofMachine machine) Denotation.request [.prim (), .branch .yes .yes] ⟨[.inl true], ()⟩ := by
  rw [Denotation.code_lit, Denotation.code_nil, Denotation.code_prim, Denotation.request, ITree.vis_bind]
  exact ITree.ret_ne_vis _ _ _

/-- The pure implementation hides a primitive request that the open tree exposes. -/
theorem pure_not_trace : ¬ linked.lift.Sat (OpenSystem.traces Kind) equation :=
  fun eq => visible (congrFun ((OpenSystem.traces_eq_iff _ _ _).mp eq).symm
    ⟨.ok ⟨[.inl true], ()⟩, .cons rfl .nil, trivial⟩)

theorem diverges :
    (⟨[], ()⟩, .diverged) ∈ concrete.lift.behavior (OpenSystem.paths Kind) recurse :=
  ⟨⟨.nil, trivial⟩, Denotation.mayDiverge_iff.mp loop_diverges⟩

theorem blocked :
    (⟨[.inl true], 0⟩, .blocked) ∈ metered.behavior (OpenSystem.paths Kind) (dup.seq chooseSeven) := by
  refine ⟨⟨.cons rfl .nil, trivial⟩, 0, _, .zero, stuck_iff.mpr ⟨(), _, rfl, ?_⟩⟩
  intro _ h; cases h

theorem spends_credit :
    (⟨[.inl true], 1⟩, .ok ⟨[.inr 7, .inl true], 0⟩) ∈
      metered.behavior (OpenSystem.operational Kind) (dup.seq chooseSeven) := by
  refine ⟨⟨.cons rfl .nil, trivial⟩, ?_⟩
  obtain ⟨k, _, hr⟩ := (runM_iff Support.optional meter (rules := .ofMachine machine) (n := 7)
    (c := .start [.prim (), .branch .yes .yes] [.inl true] 1)
    (r := .inl (.ok ⟨[.inr 7, .inl true], 0⟩))).mpr rfl
  exact ⟨k, hr⟩

private theorem free_literal (s : Store Cell Nat) (y : Reply Cell Nat)
    (h : Exec (.ofMachine machine) (Support.optional.spec meter) (.start [.lit (.inr 7)] s.stack s.world) y) :
    Reply.ok ⟨.inr 7 :: s.stack, s.world⟩ = y :=
  Option.some.inj (((Typed.Finite.lit (S := spec) (i := []) (.inr 7)).execute_iff (rules := .ofMachine machine)
    Support.optional meter s y).mpr h)

/-- Both sides can succeed on the same stack, yet the final worlds differ. -/
theorem metered_not_equation : ¬ metered.Sat (OpenSystem.operational Kind) equation := by
  intro eq
  have h := free_literal ⟨[.inl true], 1⟩ _ (eq.subset spends_credit).2
  cases h

/-- The exception empties the stack and changes the world. The suffix cannot undo it. -/
theorem changed_store :
    (⟨[.inl true], 0⟩, .error .invalidOperand ⟨[], 1⟩) ∈
      faulting.behavior (OpenSystem.operational Kind) (dup.seq chooseSeven) :=
  ⟨⟨.cons rfl .nil, rfl⟩, 1, .halt (.primError rfl)⟩

theorem fault_not_refinement :
    ¬ faulting.Sat (OpenSystem.operational Kind) ⟨_, _, .le (dup.seq chooseSeven) pushSeven⟩ := by
  intro h
  obtain ⟨_, _, hr⟩ := h changed_store
  cases (hr.terminal_unique (.step .lit (.halt .done))).2

theorem fault_not_equation : ¬ faulting.Sat (OpenSystem.denotational Kind) equation :=
  fun eq => fault_not_refinement ((OpenSystem.satisfaction_iff _ _).mpr eq).subset

theorem finite_fault_not_equation :
    ¬ faulting.Sat (OpenSystem.ordinary Kind) (equation.expand small_expandable) :=
  fun eq => fault_not_equation ((OpenSystem.ordinary_iff _ _).mp eq)

section Prefix
open Premonoidal.Concrete

/-- Meter the existing prefix operation, leaving the suffix to the categorical model. -/
def credit : Prefix spec (StateT Nat Option) :=
  fun p e valid x w =>
    if w = 0 then none else some (Premonoidal.Examples.duplicate p e valid x, w - 1)

private theorem duplicate_safe (p : Unit) {i o} (hp : Typed.PrimType spec p i o) (x : Typed.Stack spec i) :
    handler Premonoidal.Examples.duplicate p hp x = Typed.safeHandler primitive_safe p hp x :=
  Subtype.ext (Except.ok.inj ((Premonoidal.Examples.duplicate_models p i o hp x).symm.trans
    (primitive_safe.models p i o hp x)))

theorem uses_credit : handler credit = typedMeter := by
  funext p i o hp x w; have eq := duplicate_safe p hp x
  rcases hp with ⟨e, hv, s, rfl, rfl⟩
  cases w with | zero => rfl | succ n => exact congrArg (fun y => some (y, n)) eq

theorem credit_agrees : Typed.Open.Encodes meter (handler credit) :=
  uses_credit.symm ▸ meter_agrees

theorem credit_coherent : Coherent (X := metered.target.sig) machine.test (handler credit) :=
  OpenSystem.option_coherent (X := metered.target.sig) machine.test credit_agrees

/-- The disagreement also holds for the stateful premonoidal interpretation. -/
theorem metered_prefix_not_equation :
    ¬ (equation.expand small_expandable).assertion.Holds
      (OpenSystem.prefixGraph metered Support.optional credit credit_coherent) := by
  intro eq
  have h := (OpenSystem.prefix_iff metered Support.optional credit credit_coherent meter credit_agrees rfl _).mp eq
  exact metered_not_equation ((OpenSystem.satisfaction_iff _ _).mpr h)

end Prefix
end Silmaril.Calculi.Forth.TypedInstitution.Examples
