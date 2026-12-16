module

public import Silmaril.SSA.RALockTranslation.Transfer.Thms

/-! Framing a finite set of reserved lock views through Neel
Krishnaswami's named RA operations. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L X : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] [DecidableEq L] [Nominal A X]
  {P : Set (Heap A)} {Q : Set (X × Heap A)} {s : Finset A} (g : Registry A L El)

/-- Exclusive lock views retained by the holder. Histories are in
the thread's current heap. The index set has no stack order. -/
def reserves (g : Registry A L El) (F : Finset L) : Set (WStore A (Val A)) :=
  {w | BigStar (fun i => reserve (g.key i)) F w}

/-- Current heap at the thread key with the given reserved lock views. -/
def holding (g : Registry A L El) (τ : A) (P : Set (Heap A)) (F : Finset L) : Set (WStore A (Val A)) :=
  star (pre τ P) (reserves g F)

end SSA.RALockTranslation
