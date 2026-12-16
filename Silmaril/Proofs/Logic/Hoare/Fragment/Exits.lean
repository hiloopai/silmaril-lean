module

public import Silmaril.Logic.Hoare.Fragment.Kernel

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

namespace Proofs

open Kernel
universe u s
variable {I : Type u} {S : I → Type s} {E : Type s} {i j k : I}

theorem wrong_exit (x : S i) (f : S i → E) (g : S j → S k) :
    TotalCorrectness (semantics S E).logic Set.univ (leave (j := j) f) (fun _ => Set.univ) ∧
    TotalCorrectness (semantics S E).logic Set.univ (next g) (fun _ => Set.range Sum.inl) ∧
    ¬ PartialCorrectness (semantics S E).logic Set.univ (Algebra.seq (leave f) (next g))
      (fun _ => Set.range Sum.inl) := by
  refine ⟨(total_leave _ _ _).2 (fun _ _ => Set.mem_univ _),
    (total_next _ _ _).2 (fun _ _ => ⟨_, rfl⟩), fun h => ?_⟩
  obtain ⟨_, e⟩ := (partial_leave_seq _ _ _ _).1 h x (Set.mem_univ _)
  cases e

end Proofs
end Silmaril.Logic.Hoare.Fragment
