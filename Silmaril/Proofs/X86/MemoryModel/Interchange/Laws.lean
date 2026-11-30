module

public import Silmaril.X86.MemoryModel.Interchange.Defs

public section

namespace Silmaril.X86.MemoryModel.Interchange.Proofs

open Silmaril.Memory (Execution shuffles)
open Silmaril.X86.MemoryModel.Axiomatic

universe u v

theorem execution_append_iff {S : Type u} {L : Type v} {step : S → L → S → Prop}
    {s t : S} {xs ys : List L} :
    Execution step s (xs ++ ys) t ↔
      ∃ middle, Execution step s xs middle ∧ Execution step middle ys t := by
  refine ⟨?_, fun ⟨_, first, second⟩ => first.append second⟩
  induction xs generalizing s with
  | nil => exact fun h => ⟨s, .nil s, h⟩
  | cons x xs ih =>
    intro h
    cases h with
    | cons hx hrest =>
      obtain ⟨middle, first, second⟩ := ih hrest
      exact ⟨middle, .cons hx first, second⟩

private theorem append_mem_shuffles {L : Type v} {a b c d p q : List L}
    (hp : p ∈ shuffles a b) (hq : q ∈ shuffles c d) :
    p ++ q ∈ shuffles (a ++ c) (b ++ d) := by
  induction a generalizing b p with
  | nil =>
    induction b generalizing p with
    | nil =>
      have h : p = [] := by simpa [shuffles] using hp
      subst p
      simpa using hq
    | cons y b ih =>
      have h : p = y :: b := by simpa [shuffles] using hp
      subst p
      have hm := ih (p := b) (by simp [shuffles])
      cases c with
      | nil => simpa [shuffles] using hq
      | cons z c =>
        simp only [List.nil_append, List.cons_append, shuffles, List.mem_append, List.mem_map]
        exact Or.inr ⟨b ++ q, hm, rfl⟩
  | cons x a ihLeft =>
    induction b generalizing p with
    | nil =>
      have h : p = x :: a := by simpa [shuffles] using hp
      subst p
      have ha : a ∈ shuffles a [] := by cases a <;> simp [shuffles]
      have hm := ihLeft ha
      cases d with
      | nil =>
        cases c <;> simpa [shuffles] using hq
      | cons z d =>
        simp only [List.nil_append, List.cons_append, shuffles, List.mem_append, List.mem_map]
        exact Or.inl ⟨a ++ q, hm, rfl⟩
    | cons y b ihRight =>
      simp only [shuffles, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · simp only [List.cons_append, shuffles, List.mem_append, List.mem_map]
        exact Or.inl ⟨p ++ q, ihLeft hp, rfl⟩
      · simp only [List.cons_append, shuffles, List.mem_append, List.mem_map]
        exact Or.inr ⟨p ++ q, ihRight hp, rfl⟩

theorem staged_interleaved {S : Type u} {L : Type v} {step : S → L → S → Prop}
    {s t : S} {a b c d : List L} (h : Staged step s a b c d t) :
    Interleaved step s (a ++ c) (b ++ d) t := by
  obtain ⟨_, ⟨p, hp, h₁⟩, ⟨q, hq, h₂⟩⟩ := h
  exact ⟨p ++ q, append_mem_shuffles hp hq, h₁.append h₂⟩

theorem raStaged_le_ra (phase : Ev → Nat) : Lattice.Model.Le (RaStaged phase) Lattice.ra := by
  intro x h
  obtain ⟨ha, hu, hc, hcom⟩ := h
  have lift {a b : Fin x.n} (h : x.Hb a b) :
      Relation.TransGen
        (x.thinAir.union (fun a b => decide (phase (x.ev a) < phase (x.ev b)))).Holds a b :=
    Relation.TransGen.mono (r := x.thinAir.Holds) (fun {_ _} h => by
      simp only [BRel.Holds, BRel.union] at *
      simp [h]) a b h
  exact ⟨ha, hu, fun a h => hc a (lift h), fun a b h => hcom a b (lift h)⟩

theorem raStaged_iff_of_hb {x : Exec} {phase : Ev → Nat}
    (ordered : ∀ a b : Fin x.n, phase (x.ev a) < phase (x.ev b) → x.Hb a b) :
    RaStaged phase x ↔ x.Ra := by
  refine ⟨raStaged_le_ra phase x, ?_⟩
  rintro ⟨ha, hu, hc, hcom⟩
  have lower {a b : Fin x.n} (h : Relation.TransGen
      (x.thinAir.union (fun a b => decide (phase (x.ev a) < phase (x.ev b)))).Holds a b) :
      x.Hb a b := by
    have edge : ∀ u v : Fin x.n, (x.thinAir.union
        (fun a b => decide (phase (x.ev a) < phase (x.ev b)))).Holds u v → x.Hb u v := by
      intro u v huv
      simp only [BRel.Holds, BRel.union, Bool.or_eq_true, decide_eq_true_eq] at huv
      exact huv.elim (fun h => Relation.TransGen.single (r := x.thinAir.Holds) h) (ordered u v)
    exact Relation.TransGen.closed (fun {u v} => edge u v) a b h
  exact ⟨ha, hu, fun a h => hc a (lower h), fun a b h => hcom a b (lower h)⟩

end Silmaril.X86.MemoryModel.Interchange.Proofs
