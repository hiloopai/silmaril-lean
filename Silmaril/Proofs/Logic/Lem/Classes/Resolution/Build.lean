module

public import Silmaril.Proofs.Logic.Lem.Classes.Resolution.Search

public section
namespace Silmaril.Logic.Lem.Classes.Proofs
open Core

variable {F : Fragment} {n k d : Nat} {rs : List (Entry F)} {g : Goal n}
  {Γ : Ctx n d} {env : Given F Γ} {p : Evidence F g} {t : Term F Γ g.dict}

theorem resolve_iff (ht : resolve rs k g ≠ .exhausted) :
    resolve rs k g = .found p ↔ Selected rs p := by
  refine ⟨selected, fun hp => ?_⟩
  cases h : resolve rs k g
  · rw [selected_unique (selected h) hp]
  · exact False.elim (missing h (selected_derivable hp))
  · exact False.elim (ht h)

theorem collect_iff {β : Fin k → Type} (f : ∀ i, Option (β i)) (xs : ∀ i, β i) :
    collect f = some xs ↔ ∀ i, f i = some (xs i) := by
  induction k with
  | zero => simp [collect, funext_iff]
  | succ k ih =>
    simp only [collect, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, ih]
    constructor
    · rintro ⟨x, h, ys, hs, rfl⟩
      exact Fin.cases h hs
    · intro h
      refine ⟨xs 0, h 0, fun i => xs i.succ, fun i => h i.succ, ?_⟩
      funext i
      cases i using Fin.cases <;> rfl

private theorem build_sound (h : p.build env = some t) : Builds env p t := by
  induction p with
  | need q => exact .need q h
  | use r σ eq cs ih =>
    simp only [Evidence.build, Option.map_eq_some_iff, collect_iff] at h
    obtain ⟨xs, hx, rfl⟩ := h
    exact .use r σ eq cs xs (fun i => ih i (hx i))

private theorem build_complete (h : Builds env p t) : p.build env = some t := by
  induction h with
  | need _ h => exact h
  | use r σ eq cs xs _ ih =>
    simp only [Evidence.build, Option.map_eq_some_iff, collect_iff]
    exact ⟨xs, ih, rfl⟩

theorem build_iff : p.build env = some t ↔ Builds env p t := ⟨build_sound, build_complete⟩

theorem build_isSome (p : Evidence F g) (env : Given F Γ) :
    (p.build env).isSome ↔ ∀ q ∈ p.requirements, (env q).isSome := by
  induction p with
  | need q => simp [Evidence.build, Evidence.requirements]
  | use r σ eq cs ih =>
    simp only [Evidence.build, Option.isSome_map, Option.isSome_iff_exists, collect_iff]
    constructor
    · rintro ⟨xs, hx⟩ q hq
      obtain ⟨_, hl, hm⟩ := List.mem_flatten.mp hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact Option.isSome_iff_exists.mp ((ih i).mp (by simp [hx i]) q hm)
    · intro h
      have hb (i : r.Index) : ((cs i).build env).isSome := by
        apply (ih i).mpr
        intro q hq
        exact Option.isSome_iff_exists.mpr (h q
          (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hq⟩))
      exact ⟨fun i => ((cs i).build env).get (hb i), fun i => (Option.some_get _).symm⟩

theorem synth_sound (h : synth rs k env g = some t) :
    ∃ p, Selected rs p ∧ Builds env p t := by
  cases he : resolve rs k g <;> simp only [synth, he, reduceCtorEq] at h
  exact ⟨_, selected he, build_sound h⟩

theorem synth_iff (ht : resolve rs k g ≠ .exhausted) :
    synth rs k env g = some t ↔ ∃ p, Selected rs p ∧ Builds env p t := by
  refine ⟨synth_sound, fun ⟨p, hp, hb⟩ => ?_⟩
  rw [synth, (resolve_iff ht).mpr hp]
  exact build_complete hb

end Silmaril.Logic.Lem.Classes.Proofs
