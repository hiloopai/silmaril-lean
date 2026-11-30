module

public import Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter.Defs

public section

namespace Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter

open Silmaril.Elgot (iter)

universe u
variable {E S R : Type u}

private def grouped (f : S → Finite (FreeMonoid E) (R ⊕ S)) (s : S) :
    Finite (FreeMonoid E) (R ⊕ S) :=
  ofOutcomes {p | (∃ r, p.1 = .inl r ∧ p ∈ (f s).outcomes) ∨
    ∃ q u v, (.inr q, u) ∈ (f s).outcomes ∧ (p.1, v) ∈ (f q).outcomes ∧
      u * v = p.2}

/-- Expanding grouped rounds restores the same unmarked event order. -/
private theorem expand {f : S → Finite (FreeMonoid E) (R ⊕ S)} {s : S} {r : R} {w : FreeMonoid E}
    (h : Runs (grouped f) s r w) : Runs f s r w := by
  induction h with
  | done edge =>
    rcases edge with ⟨r', eq, done⟩ | ⟨next, u, v, first, second, rfl⟩
    · exact .done done
    · exact .more first (.done second)
  | more edge _ tail =>
    rcases edge with ⟨r', eq, _⟩ | ⟨next, u, v, first, second, rfl⟩
    · cases eq
    · rw [mul_assoc]
      exact .more first (.more second tail)

/-- The second conjunct pairs a pending feedback step with the head of
the run. The induction therefore works for odd and even run lengths. -/
private theorem compress {f : S → Finite (FreeMonoid E) (R ⊕ S)} {s : S} {r : R} {w : FreeMonoid E}
    (h : Runs f s r w) :
    Runs (grouped f) s r w ∧
      ∀ p u, (.inr s, u) ∈ (f p).outcomes → Runs (grouped f) p r (u * w) := by
  induction h with
  | done edge =>
    exact ⟨.done (.inl ⟨_, rfl, edge⟩), fun _ _ prev => .done (.inr ⟨_, _, _, prev, edge, rfl⟩)⟩
  | more edge _ ih =>
    refine ⟨ih.2 _ _ edge, fun p u prev => ?_⟩
    rw [← mul_assoc]
    exact .more (.inr ⟨_, _, _, prev, edge, rfl⟩) ih.1

private theorem iter_grouped (f : S → Finite (FreeMonoid E) (R ⊕ S)) : iter (grouped f) = iter f := by
  funext s
  apply outcomes_injective
  ext ⟨r, w⟩
  rw [mem_iter, mem_iter]
  exact ⟨expand, fun h => (compress h).1⟩

private def single (_ : Unit) : Finite (FreeMonoid Bool) (Unit ⊕ Unit) :=
  ofOutcomes {(.inr (), FreeMonoid.of false), (.inl (), FreeMonoid.of true)}

private theorem single_finish : CanFinish single := by
  intro s
  exact ⟨(), FreeMonoid.of true, (mem_iter _ _ _ _).2 (.done (Or.inr rfl))⟩

private theorem single_length {x : Unit ⊕ Unit} {w : FreeMonoid Bool}
    (h : (x, w) ∈ (single ()).outcomes) : w.toList.length = 1 := by
  rcases h with h | h
  · simpa using congrArg (fun z : FreeMonoid Bool => z.toList.length) (Prod.mk.inj h).2
  · simpa using congrArg (fun z : FreeMonoid Bool => z.toList.length) (Prod.mk.inj h).2

private theorem guarded (x : Unit ⊕ Unit) :
    (x, 1) ∉ (single ()).outcomes ∧ (x, 1) ∉ (grouped single ()).outcomes := by
  constructor
  · intro h
    have length := single_length h
    simp at length
  · rintro (⟨_, _, h⟩ | ⟨⟨⟩, u, v, first, second, logs⟩)
    · have length := single_length h
      simp at length
    · have length := congrArg (fun z : FreeMonoid Bool => z.toList.length) logs
      simp [single_length first, single_length second] at length

theorem ambiguity_proof :
    ∃ f g : Unit → Finite (FreeMonoid Bool) (Unit ⊕ Unit),
      CanFinish f ∧ CanFinish g ∧
        (∀ x, (x, 1) ∉ (f ()).outcomes ∧ (x, 1) ∉ (g ()).outcomes) ∧
        iter f = iter g ∧ f () ≠ g () := by
  refine ⟨single, grouped single, single_finish, ?_, guarded, (iter_grouped single).symm, ?_⟩
  · rw [CanFinish, iter_grouped]
    exact single_finish
  · intro eq
    have one : (.inr (), FreeMonoid.of false) ∈ (single ()).outcomes := Or.inl rfl
    rw [eq] at one
    rcases one with ⟨r, tag, _⟩ | ⟨q, u, v, first, second, logs⟩
    · cases tag
    · simp [single] at first second
      subst u
      subst v
      have len := congrArg (fun w : FreeMonoid Bool => w.toList.length) logs
      simp at len

end Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter
