module

public import Silmaril.SSA.FootprintCompleteness.Dispatch.Thms
import Silmaril.Proofs.SSA.FootprintCompleteness.Flatten

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness

/-- Every real heap-straight region admits one real tagged block whose
execution tree agrees at all environments. No precondition is needed.
This is a semantic representation theorem. -/
theorem flatten {l : sig.LTy} {t : Reg sig Γ l} (h : heapStraight t) :
    ∃ (u : Reg sig Γ (.arr l.erase)) (d n : ℕ), heapStraight u ∧
      Block l.erase d n (realize (model N) u) ∧
      ∀ γ, (realize (model N) u).den γ = (realize (model N) t).den γ :=
  Proofs.flatten h

end SSA.FootprintCompleteness
