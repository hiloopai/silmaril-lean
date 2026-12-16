module

public import Silmaril.SSA.RALockTranslation.Key.Thms

/-! Finite nested critical sections for Neel Krishnaswami's local
heap and RA thread machines, §§8.7, 9.4(d), 11.4. See
NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A} (g : Registry A L El)

/-- Take in list order, run the heap body, exhale in reverse order. -/
noncomputable def sourceStack (g : Registry A L El) (c : Tree (heapSig A).R X) :
    List L → Tree (sourceSig A).R X
  | [] => embed A (Heap A) One c
  | i :: rest => bracket (heapFamily (g.inv i)) (sourceStack g c rest)

/-- Save the surrounding key at each entry, including the outermost. -/
noncomputable def stack (g : Registry A L El) (c : Tree (heapSig A).R X) :
    List L → A → Tree (raLockSig A (Val A) El).R X
  | [], τ => body El τ c
  | i :: rest, τ => nested (g.family i) (g.key i) τ (stack g c rest (g.key i))

/-- The outermost section can use the pinned protocol unchanged.
Inner sections save the key of each enclosing lock. -/
noncomputable def enterStack (g : Registry A L El) (c : Tree (heapSig A).R X)
    (i : L) (rest : List L) (τ : A) : Tree (raLockSig A (Val A) El).R (X × A) :=
  withLock (g.family i) (g.key i) τ (stack g c rest (g.key i))

/-- Private input extended by the guarded heaps in entry order. -/
def lent (g : Registry A L El) (is : List L) (P : Set (Heap A)) : Set (Heap A) :=
  is.foldl (fun p i => star p (guard (g.inv i))) P

/-- The nested partition that can be returned on exit. -/
def restored (g : Registry A L El) (is : List L) (Q : Set (X × Heap A)) : Set (X × Heap A) :=
  is.foldl (fun q i => starPost q (guard (g.inv i))) Q

end SSA.RALockTranslation
