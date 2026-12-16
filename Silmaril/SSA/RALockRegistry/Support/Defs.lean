module

public import Silmaril.SSA.RALockTranslation.Compose.Thms

/-! Finite support of Neel Krishnaswami's view-lock families and the
discrete free-lock table in Parallel §§8 and 9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockRegistry

open Nom RA Machine SepAlg RALockTranslation
open scoped Pointwise

variable {A V Srt L X : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {El : Srt → Type} [∀ s, Nominal A (El s)] [DecidableEq L] [Nominal A X]
  {I : HInv A V} {l a : A} {s : Srt} {e : El s} {g : Registry A L El} {i : L}
  {F : Finset L} {B D : Finset A}

/-- The view key and the common domain of the guarded heaps.
A stored pointer need not belong to this set. -/
def footprint (I : HInv A V) (l : A) : Set A :=
  {a | a = l ∨ ∃ σ, I.pred σ ∧ σ a ≠ none}

end SSA.RALockRegistry
