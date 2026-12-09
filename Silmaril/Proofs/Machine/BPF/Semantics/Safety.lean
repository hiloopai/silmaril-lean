module

public import Silmaril.Machine.BPF.Semantics.Defs
import Silmaril.Proofs.Machine.BPF.Semantics.Classic
import Silmaril.Proofs.Machine.BPF.Semantics.Extended

public section

namespace Silmaril.Proofs.Machine.BPF.Semantics
open Silmaril.Machine.BPF
open Model Semantics

variable {P I E R F H K σ : Type}

theorem safe_iff (m : Profile P I (Run E R F)) (p : P) :
    safePrograms m p ↔ m.supported p ∧ ∀ i, ¬ ∃ es, m.allows p i (.finite es .ub) := by
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun i ⟨_, hr⟩ => h i _ hr trivial⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    rintro i (⟨_, (_ | _ | _)⟩ | _) hr hu <;> try exact hu
    exact h i ⟨_, hr⟩

theorem classic_safe_iff (support : Verifier.Pred Classic.Program) (input : I → Classic.Env)
    (p : Classic.Program) :
    safePrograms (classicProfile support input) p ↔
      support p ∧ ∀ i n f, Classic.run p (input i) n {} ≠ .ub f := by
  rw [safe_iff]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun i n f he => h i (classic_finite.mpr ⟨hs, n, ?_⟩)⟩
    rw [he]; rfl
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun i hr => ?_⟩
    obtain ⟨_, n, he⟩ := classic_finite.mp hr
    change classicResult (Classic.run p (input i) n {}) = some .ub at he
    cases ho : Classic.run p (input i) n {} <;> rw [ho] at he <;> cases he
    exact h i n _ ho

theorem extended_safe_iff (support : Verifier.Pred (Extended.Program H K)) (cfg : Extended.Config)
    (env : Extended.Environment H K σ) (input : I → Extended.State σ) (p : Extended.Program H K) :
    safePrograms (extendedProfile support cfg env input) p ↔
      support p ∧ ∀ i n d, Extended.Follows cfg p env d n (input i) →
        ∀ f t, Extended.run cfg p d n (input i) ≠ .stop (.fault (.ub f)) t := by
  rw [safe_iff]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun i n d hd f t he => h i
      (extended_finite.mpr ⟨hs, n, d, _, t, hd, he, rfl⟩)⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun i hr => ?_⟩
    obtain ⟨_, n, d, why, t, hd, he, hu⟩ := extended_finite.mp hr
    rcases why with _ | (_ | _)
    · cases hu
    · exact h i n d hd _ t he
    · cases hu

end Silmaril.Proofs.Machine.BPF.Semantics
