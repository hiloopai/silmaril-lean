module

public import Silmaril.SSA.RALockTranslation.Cut.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Cut

/-! Intermediate heap assertions in Neel Krishnaswami's §8.7
thread machine. See NOTICES/KrishnaswamiSSA for provenance. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {P : Set (Heap A)} {Q : Set (Y × Heap A)}
  {b : Tree (sourceSig A).R X} {k : X → Tree (sourceSig A).R Y}
  {s t u : Finset A}

theorem source_equivariant : (heapThreads A).Equivariant :=
  Proofs.source_equivariant

/-- Even when a call can discover fresh names, the assertion at the
call site adds at most the support of the continuation and its post. -/
theorem supports_needed (hk : FunSupports (↑s : Set A) k) (hq : Supports (↑t : Set A) Q) :
    Supports (↑(s ∪ t) : Set A) (needed k Q) :=
  Proofs.supports_needed hk hq

/-- Invert a whole sequential triple. The actions of the composite
must be admissible, so its triple entails stepwise safety. -/
theorem cut_iff (ha : Acts (TAct One (heapMachine A)) (b.bind k))
    (hb : Supports (↑u : Set A) b) (hk : FunSupports (↑s : Set A) k) (hq : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (b.bind k) P Q ↔ (heapThreads A).Triple b P (needed k Q) :=
  Proofs.cut_iff ha hb hk hq

theorem source_ret_iff (y : Y) (hq : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (Tree.ret y) P Q ↔ ∀ h ∈ P, (y, h) ∈ Q :=
  Proofs.source_ret_iff y hq

/-- The weakest preconditions of the full loop form a supported
invariant. Unfolding one round is exact even with silent back edges. -/
theorem feedback_iff {c : X → Tree (sourceSig A).R (Y ⊕ X)}
    (ha : ∀ x, Acts (TAct One (heapMachine A)) (c x)) (hk : FunSupports (↑s : Set A) c)
    (hq : Supports (↑t : Set A) Q) (x : X) :
    (heapThreads A).Triple (Tree.dagger c x) P Q ↔
      (heapThreads A).Triple (c x) P (sumPost Q (needed (Tree.dagger c) Q)) :=
  Proofs.feedback_iff ha hk hq x

end SSA.RALockTranslation
