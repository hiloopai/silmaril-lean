module

public import Silmaril.SSA.RALockTranslation.Order.Thms

/-! Composite lock transfers with independent entry and exit lists.
The heap side uses Neel Krishnaswami's unrestricted take and exhale.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t u : Finset A} (g : Registry A L El)

/-- Source takes in list order. -/
noncomputable def takeAll (g : Registry A L El) (b : Tree (sourceSig A).R X) :
    List L → Tree (sourceSig A).R X
  | [] => b
  | i :: is => takeBefore (heapFamily (g.inv i)) (takeAll g b is)

/-- Source exhales in reverse list order. -/
noncomputable def giveAll (g : Registry A L El) (b : Tree (sourceSig A).R X) :
    List L → Tree (sourceSig A).R X
  | [] => b
  | i :: is => (giveAll g b is).bind (release (heapFamily (g.inv i)))

/-- Acquire is, run the heap body and release the reverse of js. -/
noncomputable def sourceBlock (g : Registry A L El) (is js : List L) (c : Tree (heapSig A).R X) :
    Tree (sourceSig A).R X := takeAll g (giveAll g (embed A (Heap A) One c) js) is

/-- Compile both transfer lists, running the body at the caller's key. -/
noncomputable def reservedBlock (g : Registry A L El) (τ : A) (is js : List L)
    (c : Tree (heapSig A).R X) : Tree (raLockSig A (Val A) El).R X :=
  borrowAll g τ (returnAll g τ (body El τ c) js) is

end SSA.RALockTranslation
