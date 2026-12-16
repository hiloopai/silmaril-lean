module

public import Silmaril.SSA.RALockTranslation.Lift.Thms
public import Silmaril.SSA.RALockTranslation.Ownership.Thms

/-! Neel Krishnaswami's critical section, parameterized by a source heap contract.
The bind argument generalizes Model/RALock, §9.4(d). See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {i : Srt}
  {P G : Set (Heap A)} {Q : Set (X × Heap A)} {l τ : A}

/-- Exact guard translation. This also covers heaps with hidden, variable domains. -/
noncomputable def resource (l : A) (F : Fam A Unit (Heap A)) : Fam A Unit (WStore A (Val A)) where
  sat _ := pre l (F.sat ())
  fs := ⟨insert l (supp F), fun π hf _ =>
    supports_pre l (fun ρ hρ => F.funSupports ρ hρ ()) π hf⟩

/-- The lowered heap tree as a whole body in the local lock machine. -/
noncomputable def body (El : Srt → Type) [∀ i, Nominal A (El i)] (l : A)
    (c : Tree (heapSig A).R X) : Tree (raLockSig A (Val A) El).R X :=
  embed A (WStore A (Val A)) El (lower l c)

/-- Use the lock's view throughout the heap body. Release returns a new private key. -/
noncomputable def locked (f : Fam A (El i) (WStore A (Val A))) (l : A)
    (c : Tree (heapSig A).R X) (τ : A) : Tree (raLockSig A (Val A) El).R (X × A) :=
  withLock f l τ (body El l c)

end SSA.RALockTranslation
