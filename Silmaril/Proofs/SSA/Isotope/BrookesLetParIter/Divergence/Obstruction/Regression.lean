module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.Thms
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction.Regression

open Silmaril.Semantics.Brookes.Divergence

abbrev Γ : Ctx Unit SCType := .nil

def loop : LetIter.LocallyNameless.Tm Unit Instr 0 :=
  .iter .unit (.inr (.bv 0))

def loopTyping : LetIter.LocallyNameless.Derivation Instr Γ .nil loop unit :=
  .iter .unit (.inr .bv)

def etaTyping :
    LetIter.LocallyNameless.Derivation Instr Γ .nil (.let₁ loop .unit) unit :=
  .let₁ loopTyping .unit

def folded : Lowered Unit := lower (LetParIter.derivation loopTyping) PUnit.unit PUnit.unit

def eta : Lowered Unit := lower (LetParIter.derivation etaTyping) PUnit.unit PUnit.unit

theorem native_guard_rejects : ¬ LetIter.LocallyNameless.Pure false loop :=
  fun h => nomatch h

theorem parallel_guard_rejects : ¬ Parallel.Pure false (LetParIter.embed loop) :=
  fun h => nomatch h

theorem native_unit_eta : LetParIter.Equiv false Γ
    (LetParIter.derivation etaTyping) (LetParIter.derivation loopTyping) :=
  .native etaTyping loopTyping ⟨.unitEta (LetParIter.nativeTyping loopTyping)⟩

private def bodyEntry : folded.Control := .inr ⟨(), .inl ()⟩

private def bodyContinue : folded.Control := .inr ⟨(), .inr ⟨(), ()⟩⟩

private def bodyControl (i : Nat) : folded.Control :=
  if i % 2 = 0 then bodyEntry else bodyContinue

private theorem body_step (i : Nat) :
    folded.machine.Steps (bodyControl i) .silent (bodyControl (i + 1)) := by
  have alternative : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases alternative with h | h
  · have next : (i + 1) % 2 ≠ 0 := by omega
    have source : bodyControl i = bodyEntry := ite_eq_left h
    have target : bodyControl (i + 1) = bodyContinue := ite_eq_right next
    rw [source, target]
    exact ⟨_, ⟨_, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · have current : i % 2 ≠ 0 := by omega
    have next : (i + 1) % 2 = 0 := by omega
    have source : bodyControl i = bodyContinue := ite_eq_right current
    have target : bodyControl (i + 1) = bodyEntry := ite_eq_left next
    rw [source, target]
    exact ⟨_, ⟨rfl, rfl⟩, rfl⟩

private def run (s : Store) : folded.machine.InfiniteRun folded.entry s where
  control
    | 0 => folded.entry
    | i + 1 => bodyControl i
  store _ := s
  label _ := .silent
  starts := rfl
  initialStore := rfl
  steps
    | 0 => ⟨rfl, rfl⟩
    | i + 1 => body_step i
  realizes _ := rfl

/-- Native unit eta leaves the canonical machine in the original diverging operand. -/
theorem unit_eta_silent (s : Store) :
    eta.machine.SilentDivergence eta.entry s [] ∧
      folded.machine.SilentDivergence folded.entry s [] := by
  let etaRun : eta.machine.InfiniteRun eta.entry s :=
    (run s).mapControl (host := eta.machine) Sum.inl (by
      intro c label c' h
      exact Machine.bind_steps_left_iff.mpr h)
  exact ⟨⟨etaRun, 0, rfl, fun _ _ => rfl⟩, ⟨run s, 0, rfl, fun _ _ => rfl⟩⟩

theorem unit_eta_completed : eta.completed = folded.completed :=
  completed_equiv native_unit_eta PUnit.unit PUnit.unit

end Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction.Regression
