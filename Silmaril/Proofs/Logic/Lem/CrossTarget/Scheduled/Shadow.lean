module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Shadow

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
open Classes
variable {F : Core.Fragment} {n : Nat} {g : Goal n} {rs : List (Entry F)}

private theorem priority (all : List (Entry F)) {r : Entry F} (hr : r ∈ rs) :
    (∃ l u, rs = l ++ r :: u ∧ ∀ q ∈ l, ¬ Viable all g q) ↔ ¬ Preempts all g r rs := by
  induction rs with
  | nil => cases hr
  | cons a as ih =>
    by_cases hit : a = r
    · subst a
      exact ⟨fun _ h => h.1 rfl, fun _ => ⟨[], as, rfl, by simp⟩⟩
    have rest := ih ((List.mem_cons.mp hr).resolve_left (Ne.symm hit))
    constructor
    · rintro ⟨_ | ⟨b, l⟩, u, he, bad⟩
      · exact (hit (List.cons.inj he).1).elim
      · obtain ⟨rfl, eq⟩ := List.cons.inj he
        have tail := rest.mp ⟨l, u, eq, fun q h => bad q (.tail _ h)⟩
        exact fun h => h.2.elim (bad a (.head _)) tail
    · intro h
      obtain ⟨l, u, eq, bad⟩ := rest.mpr fun e => h ⟨hit, .inr e⟩
      refine ⟨a :: l, u, congrArg (List.cons a) eq, ?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun e => h ⟨hit, .inl e⟩
      · exact bad q mem

public theorem selected {p : Evidence F g} (old : Selected rs p) (newer : List (Entry F)) :
    Selected (newer ++ rs) p ↔ ¬ Shadowed (newer ++ rs) p := by
  induction old with
  | need p => exact ⟨fun _ h => h, fun _ => .need p⟩
  | @use g r σ eq xs rigid pos _ ih =>
    obtain ⟨l, u, he, _⟩ := pos
    have hr : r ∈ newer ++ rs := by simp [he]
    have first := priority (g := g) (newer ++ rs) hr
    constructor
    · intro h
      cases h with
      | use _ _ _ _ _ pos kids =>
        exact fun e => e.elim (first.mp pos) (fun ⟨i, b⟩ => (ih i).mp (kids i) b)
    · intro h
      exact .use r σ eq xs rigid (first.mpr fun e => h (.inl e))
        (fun i => (ih i).mpr fun e => h (.inr ⟨i, e⟩))

public theorem append {ms ns ks} (a : Grouping.Table rs ks) (b : Grouping.Table ms ns) :
    Grouping.Table (rs ++ ms) (ks ++ ns) := by
  induction a with
  | nil => exact b
  | cons r v h _ ih => exact .cons r v h ih

open Core

private theorem prepend (old : Derivable rs g) (newer : List (Entry F)) : Derivable (newer ++ rs) g := by
  induction old with
  | need p => exact .need p
  | use r σ mem eq rigid _ ih => exact .use r σ (List.mem_append_right newer mem) eq rigid ih

public theorem rebuild {p : Evidence F g} (old : Selected rs p) (newer : List (Entry F)) {depth}
    (decided : Classes.resolve (newer ++ rs) depth g ≠ .exhausted) :
    ∃ q, Classes.resolve (newer ++ rs) depth g = .found q ∧
      ∀ {m} {Γ : Ctx n m} (env : Given F Γ),
        (Classes.synth (newer ++ rs) depth env g).isSome ↔ ∀ i ∈ q.requirements, (env i).isSome := by
  cases h : Classes.resolve (newer ++ rs) depth g with
  | exhausted => exact (decided h).elim
  | missing => exact (Classes.resolve_missing h (prepend old.derivable newer)).elim
  | found q =>
    refine ⟨q, rfl, fun {_} {_} env => ?_⟩
    rw [Classes.synth, h]
    exact q.build_isSome env

variable {m : Nat} {Γ : Ctx n m} {τ : Ty n}

public theorem retains_iff (prior newer : List (Classes.Entry F)) (u : Term (Classes.source F) Γ τ) :
    Classes.Retains prior (newer ++ prior) u ↔ ¬ ShadowedUse prior (newer ++ prior) u := by
  induction u with
  | var _ | bool _ => simp [ShadowedUse, ToHOL.refs, Classes.Retains]
  | global ref =>
    cases ref
    simp only [Classes.Retains, ShadowedUse, ToHOL.refs, List.mem_singleton, exists_eq_left]
    constructor
    · rintro h ⟨i, p, old, bad⟩
      exact (selected old newer).mp (h i p old) bad
    · intro h i p old
      exact (selected old newer).mpr fun bad => h ⟨i, p, old, bad⟩
  | lam _ ih => exact ih
  | app f x hf hx =>
    rw [Classes.Retains, hf, hx]
    simp only [ShadowedUse, ToHOL.refs, List.mem_append, or_and_right, exists_or, not_or]

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
