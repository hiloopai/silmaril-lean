module

public import Silmaril.SSA.Refinement.IndexedPosts.Defs
import Silmaril.Proofs.SSA.Refinement.IndexedPosts

/-! Knowledge-indexed posts in Neel Krishnaswami's *ssa-v2*,
concurrent/invariant-safety.md §4, (H2) and (H3).
These tests use the four observations of the published pool order. -/

public section
namespace SSA.Refinement.IndexedPosts

open Nom SepAlg Pool Machine
open scoped ProdAlg
universe u

section General
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {D : Finset A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}

/-- Change the return post on supersets of the initial names only.
At a fork the child's own posts are unchanged. -/
theorem above (hs : M.SafeDRev sem Q Sp D c p)
    (hQ : ∀ d, D ⊆ d → Q d ⊆ Q' d) : M.SafeDRev sem Q' Sp D c p :=
  Proofs.above hs hQ

/-- A fresh child contributes a known name to the parent's continuation,
even when the handle is later consumed. -/
theorem fork_count {P R : F}
    {κ : (thrSigF A F S).R ⟨.inr .fork, (P, R)⟩ → Tree (thrSigF A F S).R X}
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p) :
    M.SafeDRev sem (atLeast (D.card + 1)) Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p :=
  Proofs.fork_count hs

/-- Return component of (H2). A monotone return post survives an enlarged
start and later environment moves. Stop compatibility is tested at each
start, so the stop post need not itself be monotone for this conclusion. -/
theorem returns_of_safe (hs : M.SafeDRev sem Q Sp D c p) (hQ : Monotone Q) :
    Returns M sem Q Sp D c p :=
  Proofs.returns_of_safe hs hQ

end General

end SSA.Refinement.IndexedPosts
