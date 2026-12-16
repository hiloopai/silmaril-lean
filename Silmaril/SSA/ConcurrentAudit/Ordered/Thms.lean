module

public import Silmaril.SSA.ConcurrentAudit.Ordered.Defs
import Silmaril.Proofs.SSA.ConcurrentAudit.Ordered

/-! New proof and counterexample for D9 of Neel Krishnaswami's
concurrent model §5.1. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit

open Nom SepAlg

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] [Nominal A Y] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c c' : Tree (thrSigF A F S).R X} {d d' : X → Tree (thrSigF A F S).R Y}
  {Q : Finset A → Set (X × Part A W F)}

/-- D9 on the pinned open pool order. With the source post and comparison
on that post, the missing condition is exactly safety of the target composite. -/
theorem bind_order_iff (w1 : NomSepAlg.W1 A W) (pers : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (mono : ∀ G G', G ⊆ G' → Q G ⊆ Q G')
    (sd : FunSupports (↑D : Set A) d) (sd' : FunSupports (↑D : Set A) d')
    (le : Pool.Le M sem D c c' p) (hc : M.SafeD sem Q (fun _ => ∅) D c p)
    (hk : ∀ G x p', D ⊆ G → Supports (↑G : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
      (x, p') ∈ Q G → Pool.Le M sem G (d x) (d' x) p') :
    Pool.Le M sem D (c.bind d) (c'.bind d') p ↔ Pool.SafeRet M sem D (c'.bind d') p :=
  Proofs.bind_order_iff w1 pers he hi hs mono sd sd' le hc hk

/-- A common safe post for both prefixes supplies the condition. -/
theorem bind_order (w1 : NomSepAlg.W1 A W) (pers : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (mono : ∀ G G', G ⊆ G' → Q G ⊆ Q G')
    (sd : FunSupports (↑D : Set A) d) (sd' : FunSupports (↑D : Set A) d')
    (le : Pool.Le M sem D c c' p)
    (hc : M.SafeD sem Q (fun _ => ∅) D c p) (hc' : M.SafeD sem Q (fun _ => ∅) D c' p)
    (hk : ∀ G x p', D ⊆ G → Supports (↑G : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
      (x, p') ∈ Q G → Pool.Le M sem G (d x) (d' x) p') :
    Pool.Le M sem D (c.bind d) (c'.bind d') p :=
  (bind_order_iff w1 pers he hi hs mono sd sd' le hc hk).mpr
    (Machine.SafeD.bind sd' (Finset.Subset.refl D) hc' fun G x q hG hx mem => (hk G x q hG hx mem).safe')

namespace Ordered

open scoped ProdAlg

/-- These computations are all embeddings of base trees, so none stops the thread. -/
theorem embedded :
    (∃ t : I.T Bit, Tree.thrF t = source) ∧
    (∃ t : I.T Bit, Tree.thrF t = target) ∧
    ∀ b, ∃ t : I.T Unit, Tree.thrF t = suffix b :=
  Proofs.embedded

/-- The continuation needs only the name 0. -/
theorem supported : FunSupports (↑({0} : Finset ℕ) : Set ℕ) suffix := Proofs.supported

/-- Both prefixes are safe, and the right includes all open observations of the left. -/
theorem prefixes (D : Finset ℕ) : Pool.Le I.Mt T.sem D source target input :=
  Proofs.prefixes D

/-- The left always returns the first summand. -/
theorem source_safe (D : Finset ℕ) :
    I.Mt.SafeD T.sem post (fun _ => ∅) D source input :=
  Proofs.source_safe D

/-- The same continuation on both sides meets the comparison at every source exit. -/
theorem continuation (D : Finset ℕ) (b : Bit) (p : P) (h : (b, p) ∈ post D) :
    Pool.Le I.Mt T.sem D (suffix b) (suffix b) p :=
  Proofs.continuation D b p h

/-- The added result can lead to a fault at the empty heap. -/
theorem target_unsafe (D : Finset ℕ) : ¬ Pool.SafeRet I.Mt T.sem D (target.bind suffix) input :=
  Proofs.target_unsafe D

/-- Thus the left post alone does not suffice, even with all names known. -/
theorem bind_fails (D : Finset ℕ) :
    ¬ Pool.Le I.Mt T.sem D (source.bind suffix) (target.bind suffix) input :=
  fun h => target_unsafe D h.safe'

end Ordered

end SSA.ConcurrentAudit
