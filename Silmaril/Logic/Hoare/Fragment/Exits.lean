module

public import Silmaril.Logic.Hoare.Fragment.Kernel
import Silmaril.Proofs.Logic.Hoare.Fragment.Exits

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

namespace Kernel
universe u s
variable {I : Type u} {S : I → Type s} {E : Type s} {i j k : I}

/-- Both operands are totally correct, entry to the sequel is unrestricted,
and its normal-output post is exactly the one wanted by the composite.
Nevertheless the composite violates even partial correctness: the
first operand can leave without executing the second. -/
theorem wrong_exit (x : S i) (f : S i → E) (g : S j → S k) :
    TotalCorrectness (semantics S E).logic Set.univ (leave (j := j) f) (fun _ => Set.univ) ∧
    TotalCorrectness (semantics S E).logic Set.univ (next g) (fun _ => Set.range Sum.inl) ∧
    ¬ PartialCorrectness (semantics S E).logic Set.univ (Algebra.seq (leave f) (next g))
      (fun _ => Set.range Sum.inl) :=
  Proofs.wrong_exit x f g

end Kernel

end Silmaril.Logic.Hoare.Fragment
