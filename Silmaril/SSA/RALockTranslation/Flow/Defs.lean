module

public import Silmaril.SSA.RALockTranslation.Block.Thms
public import Silmaril.SSA.RALockTranslation.Cut.Thms

/-! Composition of named transfers on Neel Krishnaswami's heap and
RA thread machines. See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L X Y : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [Nominal A X] [Nominal A Y]
  {g : Registry A L El} {τ : A} {r : Bool} {K H : Finset L}
  {out : X → Finset L} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (sourceSig A).R X} {d : Tree (raLockSig A (Val A) El).R X}
  {s t : Finset A}

/-- Private ownership and reservations at entry. Retirement allows
a disjoint heap of zero-valued histories besides the live part. -/
def carry (g : Registry A L El) (τ : A) (retire : Bool)
    (P : Set (Heap A)) (K : Finset L) : Set (WStore A (Val A)) :=
  holding g τ (if retire then star P (zeros A) else P) K

/-- At exit, the set of reserved views can depend on the result. -/
def carried (g : Registry A L El) (τ : A) (retire : Bool)
    (Q : Set (X × Heap A)) (out : X → Finset L) : Set (X × WStore A (Val A)) :=
  {z | z.2 ∈ carry g τ retire {h | (z.1, h) ∈ Q} (out z.1)}

/-- Syntax-directed compilation at a fixed private view key.
The indices specify held locks at entry and for each return value.
There are no heap assertions or semantic triples in the rules. -/
inductive Plan (g : Registry A L El) (τ : A) (retire : Bool) :
    {X : Type} → [Nominal A X] → Finset L → (X → Finset L) →
      Tree (sourceSig A).R X → Tree (raLockSig A (Val A) El).R X → Prop
  | ret {X : Type} [Nominal A X] (out : X → Finset L) (x : X) :
      Plan g τ retire (out x) out (Tree.ret x) (Tree.ret x)
  | block {X : Type} [Nominal A X] (is js : List L) (K H : Finset L)
      {b : Tree (heapSig A).R X} {s : Finset A}
      (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
      (balance : is.toFinset ∪ K = js.toFinset ∪ H)
      (hs : Supports (↑s : Set A) b)
      (ha : retire = false → Acts (fun a : (heapSig A).Act => a.kind ≠ .free) b) :
      Plan g τ retire K (fun _ => H) (sourceBlock g is js b) (reservedBlock g τ is js b)
  | bind {X Y : Type} [Nominal A X] [Nominal A Y]
      {K : Finset L} {mid : X → Finset L} {out : Y → Finset L}
      {b : Tree (sourceSig A).R X} {b' : Tree (raLockSig A (Val A) El).R X}
      {k : X → Tree (sourceSig A).R Y} {k' : X → Tree (raLockSig A (Val A) El).R Y}
      {s t u : Finset A} (hk : FunSupports (↑s : Set A) k) (hk' : FunSupports (↑t : Set A) k')
      (hm : FunSupports (↑u : Set A) (fun x => reserves g (mid x)))
      (head : Plan g τ retire K mid b b')
      (tail : ∀ x, Plan g τ retire (mid x) out (k x) (k' x)) :
      Plan g τ retire K out (b.bind k) (b'.bind k')
  | loop {X Y : Type} [Nominal A X] [Nominal A Y]
      {entry : X → Finset L} {out : Y → Finset L}
      {b : X → Tree (sourceSig A).R (Y ⊕ X)}
      {b' : X → Tree (raLockSig A (Val A) El).R (Y ⊕ X)}
      {s t u : Finset A} (hb : FunSupports (↑s : Set A) b) (hb' : FunSupports (↑t : Set A) b')
      (hm : FunSupports (↑u : Set A) (fun x => reserves g (entry x)))
      (round : ∀ x, Plan g τ retire (entry x) (Sum.elim out entry) (b x) (b' x)) (x : X) :
      Plan g τ retire (entry x) out (Tree.dagger b x) (Tree.dagger b' x)

end SSA.RALockTranslation
