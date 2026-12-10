module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Partial.Defs

public section

namespace Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.SSA.LambdaRTL Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V L α : Type w} {F : Type v} [DecidableEq L]

private theorem repeat_iff (ℓ : L) (f : α × (V → α) → Part (Transfer V L α))
    (p : α × (V → α)) (e : Transfer V L α) :
    Repeat ℓ (fun q b => b ∈ f q) p e ↔ e ∈ Elgot.iter (fun q => Loop.routeRTL ℓ <$> f q) p := by
  rw [Elgot.Part.mem_iter_iff]
  constructor
  · intro h
    induction h with
    | done hit ne =>
      exact .done ((Part.mem_map_iff _).mpr ⟨_, hit, by simp [Loop.routeRTL, ne]⟩)
    | again hit _ ih =>
      exact .more ((Part.mem_map_iff _).mpr ⟨_, hit, by simp [Loop.routeRTL]⟩) ih
  · intro h
    induction h with
    | done hit =>
      obtain ⟨b, hb, eq⟩ := (Part.mem_map_iff _).mp hit
      unfold Loop.routeRTL at eq
      split at eq
      · cases eq
      · cases eq; exact .done hb ‹_›
    | more hit _ ih =>
      obtain ⟨⟨l, q⟩, hb, eq⟩ := (Part.mem_map_iff _).mp hit
      unfold Loop.routeRTL at eq
      split at eq
      · cases eq; have he : l = ℓ := ‹(l, q).1 = ℓ›; subst l; exact .again hb ih
      · cases eq

variable [DecidableEq V]

theorem runs_iff (m : Model F Part α) (r : Loop.Region V L F) (σ : V → α) (e : Transfer V L α) :
    Runs m r σ e ↔ e ∈ r.evalRTL m σ := by
  induction r generalizing σ e with
  | br => simp only [Runs, Loop.Region.evalRTL, Part.pure_eq_some, Part.mem_some_iff]
  | let1 _ _ _ ih =>
    simp only [Runs, Loop.Region.evalRTL, Part.bind_eq_bind, Part.mem_bind_iff, ih]
  | let2 _ _ _ _ ih =>
    rw [Loop.Region.evalRTL, bind_assoc]
    simp only [Runs, Part.bind_eq_bind, Part.mem_bind_iff, ih]
  | case _ _ _ _ _ ir is =>
    rw [Loop.Region.evalRTL, bind_assoc]
    simp only [Runs, Part.bind_eq_bind, Part.mem_bind_iff]
    refine exists_congr fun a => and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ => ?_
    cases c <;> simp only [ir, is]
  | join _ _ _ _ ir it =>
    simp only [Runs, Loop.Region.evalRTL, Part.bind_eq_bind, Part.mem_bind_iff, ir, it]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    split <;> simp only [Part.pure_eq_some, Part.mem_some_iff]
  | loop _ ℓ x t ir it =>
    have call : (fun p : α × (V → α) => Runs m t (upd p.2 x p.1)) =
        (fun p e => e ∈ t.evalRTL m (upd p.2 x p.1)) :=
      funext fun _ => funext fun _ => propext (it _ _)
    simp only [Runs, Loop.Region.evalRTL, Part.bind_eq_bind, Part.mem_bind_iff, ir, call]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    split
    · exact repeat_iff ℓ _ _ _
    · exact Part.mem_some_iff.symm

end Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured
