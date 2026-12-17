module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Run.SysSteps.Thms
public import Silmaril.SSA.TotalRuns.Steps.Defs

/-! Comparison with Neel Krishnaswami's ssa-v2, total runs §9. -/

public section
namespace SSA.TotalRuns.Proofs

variable {Y : Type*} (S : Sys Y) (s : Y)

theorem stepsInf_iff : S.StepsInf s ↔ (∃ t, S.Reach s t ∧ S.bot t) ∨ InfSteps S s := by
  constructor
  · intro h
    by_cases hb : ∃ t, S.Reach s t ∧ S.bot t
    · exact .inl hb
    right
    refine ⟨fun t => S.Reach s t ∧ S.StepsInf t, ⟨.refl s, h⟩, ?_⟩
    rintro t ⟨ht, hi⟩
    obtain ⟨u, hu, bot | ⟨v, step, hv⟩⟩ := hi.unfold
    · exact (hb ⟨u, ht.trans hu, bot⟩).elim
    · exact ⟨u, v, hu, step, (ht.trans hu).tail (.inl step), hv⟩
  · rintro (⟨t, ht, bot⟩ | ⟨I, hs, next⟩)
    · exact ⟨fun u => S.Reach u t, ht, fun _ hu => ⟨t, hu, .inl bot⟩⟩
    · refine ⟨I, hs, ?_⟩
      intro u hu
      obtain ⟨v, w, hv, step, hw⟩ := next u hu
      exact ⟨v, hv, .inr ⟨w, step, hw⟩⟩

end SSA.TotalRuns.Proofs
