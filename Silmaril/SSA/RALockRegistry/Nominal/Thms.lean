module

public import Silmaril.SSA.RALockRegistry.Support.Thms
import Silmaril.Proofs.SSA.RALockRegistry.Nominal

/-! Nominal indexing of Neel Krishnaswami's view locks, Parallel §9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry

open Nom RA Machine SepAlg RALockTranslation Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]
  {I : HInv A (Val A)} {k : Heap A}

/-- The map of names to families is equivariant under permutations
fixing the invariant's parameters. No additional key parameter is needed. -/
theorem family_map (I : HInv A (Val A)) :
    FunSupports (↑I.s : Set A) (fun l : A => viewLock (El := One) I l () ()) :=
  Proofs.family_map I

/-- All keys off the domain yield distinct, realizable entries. -/
theorem family_injective (hk : k ∈ guard I) :
    Function.Injective (fun l : {l : A // k.val l = none} =>
      (⟨(), viewLock (El := One) I l.val () ()⟩ : Σ s : Unit, Fam A (One s) (WStore A (Val A)))) :=
  Proofs.family_injective hk

end SSA.RALockRegistry
