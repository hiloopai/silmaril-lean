module

public import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Unfold
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeFin.Thms

/-!
# Reading one more root

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4
and `theorems.md` P7, revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Extends his `TEqRev.le_trunc` and `TEqRev.showsFin` with the third
finite observation. Reserve one thread-node level at every live endpoint.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (hI0 : ∀ a w, M.step a w ≠ some ∅)

omit [MulAction (FinPerm A) E.Q] [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem dead_forward {σ τ : Cfg A S W F X} {q : E.Q}
    {R H : Tree (thrSigF A F S).R X → Tree (thrSigF A F S).R X → Prop}
    (rel : PRel R Eq σ τ) (head : ∀ a b, R a b → a ≠ ⊥ → Head H Eq a b)
    (dead : (sys M sem E).Dead (D, σ, q)) : (sys M sem E).Dead (D, τ, q) := by
  have rr : PRel (fun _ _ => True) Eq τ σ :=
    rel.flip.mono (fun _ _ _ => trivial) (fun _ _ h => h.symm)
  refine dead_rel rr ?_ dead
  intro i b a p hb ha
  obtain ⟨b', hb', h⟩ := rel.thr ha
  obtain rfl : b = b' := (Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))).1
  cases head a b h (fun e => dead.1 ⟨i, p, e ▸ ha⟩) with
  | ret eq => exact .ret eq.symm
  | node _ => exact .node fun _ => trivial

omit [∀ k, Nominal A (S.Arg k)] in
theorem of_trunc (h : ∀ n, ShowsStuckS M sem Sp s (Tree.trunc (n + 1) c) (Tree.trunc (n + 1) d) p) :
    ShowsStuckS M sem Sp s c d p := by
  rintro E _ D q t T o sub start stop fit q' ⟨K, σ, run, live, dead⟩
  obtain ⟨n, bound⟩ := reach_trunc run
  obtain ⟨τ, pre, rel⟩ := bound 1 (Cfg.one T t (Tree.trunc (n + 1) c) p o)
    (prel_one_of T t ⟨n + 1, by omega, rfl⟩ p o)
  have small := dead_forward rel (fun _ _ => head_cutAbove (j := 0)) dead
  obtain ⟨L, ξ, post, live', dead'⟩ := h n E D q t T o sub start stop (fits_one_iff.mp fit) q'
    ⟨K, τ, pre, rel.pool.dom_eq.symm ▸ live, small⟩
  have cut : PRel IsCut Eq (Cfg.one T t (Tree.trunc (n + 1) d) p o) (Cfg.one T t d p o) :=
    prel_one_of T t ⟨n + 1, rfl⟩ p o
  obtain ⟨υ, full, rel'⟩ := reach_of_trunc post cut
  exact ⟨L, υ, full, rel'.pool.dom_eq.symm ▸ live', dead_forward rel' (fun _ _ => head_isCut) dead'⟩

include hW hM hE hI hsem hI0 in
private theorem at_depth (k : ℕ) (hQ : Monotone Q) (hSp : Monotone Sp)
    (h : M.TEqRev sem Q Sp s c d p) :
    Observations.Order M sem {Observations.dead} Sp s (Tree.trunc k c) (Tree.trunc k d) p := by
  induction k generalizing Q Sp s c d p with
  | zero => exact Observations.Order.refl (Machine.safeD_botRev _ Sp s p)
  | succ k ih =>
    refine unfolding hW hM hE hI hsem hI0 ?_ hSp (h.truncF hE hI hW hQ hSp k)
    rintro _ _ _ _ _ _ hSp' ⟨hQ', _, _, eq, rfl, rfl⟩
    exact ih hQ' hSp' eq

include hW hM hE hI hsem hI0 in
theorem typed (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp s c d p) :
    ShowsStuckS M sem Sp s c d p :=
  of_trunc fun n => (OpenLock.Correspondence.order_iff.mp
    (at_depth hW hM hE hI hsem hI0 (n + 1) hQ hSp h)).2

end SSA.Refinement.TypedEndpoints.Proofs
