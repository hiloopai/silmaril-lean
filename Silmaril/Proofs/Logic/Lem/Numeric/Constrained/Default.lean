module

public import Silmaril.Logic.Lem.Classes.Resolution.Defs

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Proofs
open Classes (Entry Goal Viable)
variable {F : Core.Fragment} {n m : Nat} {head : Core.TypeCtor} {ws : Fin head.numArity → Nat}
  {ts : Fin head.arity → Core.Ty n}

private theorem not_flat {a : Core.Ty m} {σ : Fin m → Core.Ty n}
    (h : a.subst σ = .named head ws ts) (sized : head.numArity ≠ 0) : Classes.flat a = false := by
  cases a <;> simp_all [Classes.flat, Core.Ty.subst]

theorem priority {rs : List (Entry F)} {c : Classes.Class} {r : Entry F}
    (h : rs.find? (fun e => decide (e.profile.cls = c) && e.profile.isDefault) = some r)
    (sized : head.numArity ≠ 0) :
    ∃ left right, rs = left ++ r :: right ∧
      ∀ e ∈ left, ¬ Viable rs (Goal.mk c (.named head ws ts)) e := by
  obtain ⟨_, l, t, split, skipped⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨l, t, split, ?_⟩
  rintro e he ⟨σ, eq, _⟩
  have hc : e.profile.cls = c := congrArg Goal.cls eq
  have hf : e.profile.isDefault = false := by simpa [hc] using skipped e he
  have flat := e.valid.1
  have unfit := not_flat (congrArg Goal.arg eq) sized
  simp [hf, unfit] at flat

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Proofs
