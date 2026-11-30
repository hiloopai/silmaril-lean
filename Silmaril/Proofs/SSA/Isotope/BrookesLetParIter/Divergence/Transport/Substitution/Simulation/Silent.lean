module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

private theorem silent_path_to_return {X A : Type} {p : Machine Store X A} {x : X} {a : A}
    {n : Nat} (h : SilentReturn p a n x) (s : Store) :
    ∃ y log, p.Path (x, s) log (y, s) ∧ Machine.Path.visible log = [] ∧ p.inspect y = .inl a := by
  induction h with
  | done h => exact ⟨_, [], .nil _, rfl, h⟩
  | step enabled _ _ ih =>
      obtain ⟨_, hs⟩ := enabled
      obtain ⟨y, log, path, visible, hret⟩ := ih hs
      exact ⟨y, _, .cons hs rfl path, visible, hret⟩

private def toReturning {A : Type} (p : Lowered A) (a : A) :
    Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine (Lowered.returning a).machine where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := fun n x _ => SilentReturn p.machine a n x
  step := by
    intro n x y dest label s t related hs hr
    cases related with
    | done h => simp only [Machine.Steps, h] at hs
    | @step n x _ silent next =>
        have he := silent hs
        subst label
        change s = t at hr
        subst t
        exact ⟨n, y, [], .nil _, rfl, next hs, fun _ => Nat.lt_succ_self n⟩
  returns := by
    intro n x y b related returned s
    cases related with
    | done h =>
        have e : a = b := Sum.inl.inj (h.symm.trans returned)
        subst b
        exact ⟨y, [], .nil _, rfl, rfl⟩
    | step enabled _ _ =>
        obtain ⟨_, hs⟩ := enabled
        simp only [Machine.Steps, returned] at hs

private def fromReturning {A : Type} (p : Lowered A) (a : A) :
    Machine.WeakSimulation.{0, 0, 0, 0, 0} (Lowered.returning a).machine p.machine where
  Rank := PUnit
  decrease := emptyWf.rel
  wellFounded := emptyWf.wf
  relates := fun _ _ y => ∃ n, SilentReturn p.machine a n y
  step := by
    intro _ _ _ _ _ _ _ _ hs _
    exact hs.elim
  returns := by
    intro _ x y b related returned s
    have e : a = b := Sum.inl.inj returned
    subst b
    obtain ⟨_, hy⟩ := related
    exact silent_path_to_return hy s

theorem silentReturn_mutuallySimulates {A : Type} {p : Lowered A} {a : A} {n : Nat}
    (h : p.SilentReturn a n) : p.MutuallySimulates (Lowered.returning a) :=
  ⟨⟨toReturning p a, n, h⟩, ⟨fromReturning p a, PUnit.unit, n, h⟩⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation
