module

public import Silmaril.SSA.RALockTranslation.Retired.Thms

/-! Keep a caller's view key using fork and join in Neel Krishnaswami's RA
machine. This additional protocol uses the original lock families.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P G : Set (Heap A)} {Q : Set (X × Heap A)}
  {τ : A} {s t : Finset A}

/-- Fork the caller's view, run with the copy, then join the returned
view back into the caller's original key. -/
noncomputable def keepKey (τ : A) (k : A → Tree (raLockSig A (Val A) El).R (X × A)) :
    Tree (raLockSig A (Val A) El).R X :=
  (memOp El (⟨.fork, τ⟩ : (raSig A (Val A)).Act)).bind fun n =>
    (k n).bind fun r => (memOp El (⟨.join, (τ, r.2)⟩ : (raSig A (Val A)).Act)).bind fun _ =>
      Tree.ret r.1

/-- A section composable as the body of another section. -/
noncomputable def nested {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (l τ : A)
    (b : Tree (raLockSig A (Val A) El).R X) : Tree (raLockSig A (Val A) El).R X :=
  keepKey τ fun n => withLock f l n b

end SSA.RALockTranslation
