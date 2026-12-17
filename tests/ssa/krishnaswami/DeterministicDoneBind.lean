module

import Silmaril.SSA.DeterministicDoneBind.Thms
import Silmaril.SSA.DeterministicThrough.Clean.Thms

/-! Public clients for Neel Krishnaswami's revised §7.14 (T4) and (T5). -/

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q] {G D : Finset A} {q : E.Q}
  {T : Tbl A W F} {t : A} {o : Option F} {p : Part A W F}

include hW hP hE hI hsem

-- Feed the continuation premise of DetR.seq and the validity from LeRet
-- into revised T4. Get a clean return without splitting the supplied run.
example {c : Tree (thrSigF A F S).R Z} {d : Z → Tree (thrSigF A F S).R Y}
    {Mid : Finset A → Set (Z × Part A W F)} {v : Tree (thrSigF A F S).R Y}
    (hc : ValidRuns M sem Mid (fun _ => ∅) D c p) (ht : DetThruDone M sem D c p)
    (next : ∀ K z r, D ⊆ K → Supports (↑K : Set A) (Tree.ret z : Tree (thrSigF A F S).R Z) →
      supp r ⊆ K → (∃ L, K ⊆ L ∧ (z, r) ∈ Mid L) → DetThruDone M sem K (d z) r)
    (le : LeRet M sem D v (Tree.bind c d) p)
    (sub : D ⊆ G) (st : Start E G T t p o q) (fit : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (endRun : ∃ σ q', Ends M sem E G (Cfg.one T t (Tree.bind c d) p o) q σ q') :
    ∃ L y r, (sys M sem E).SReach (G, Cfg.one T t (Tree.bind c d) p o, q) (L, Cfg.oneRet T t y r o, q) := by
  have h := SC.Pool.DetThruDone.seq hW hP hE hI hsem hc ht (fun K z r sub hz hr hm =>
    next K z r sub (Tree.supports_ret_iff.mpr hz) hr ⟨K, subset_rfl, hm⟩) le.valid'
  exact (h E G q t T o sub st fit).1 endRun

-- Replay from the caller's solo empty endpoint, even if its shape was unspecified.
example {b : Z → Tree (thrSigF A F S).R (Y ⊕ Z)} {sd L : Finset A} {a : Z}
    {J : Finset A → Set (Z × Part A W F)} {σ : Cfg A S W F Y}
    (body : FunSupports (↑sd : Set A) b)
    (valid : ∀ K i r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret i : Tree (thrSigF A F S).R Z) →
      (i, r) ∈ J K → ValidRuns M sem (fun N => sumPost Set.univ (J N)) (fun _ => ∅) K (b i) r)
    (through : ∀ K i r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret i : Tree (thrSigF A F S).R Z) →
      (i, r) ∈ J K → DetThruDone M sem K (b i) r)
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z)) (hm : (a, p) ∈ J D)
    (sub : D ⊆ G) (st : Start E G T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger b a) p o) (E.part q))
    (run : (sys M sem E).SReach (G, Cfg.one T t (Tree.dagger b a) p o, q) (L, σ, q))
    (empty : σ.pool.dom = ∅) :
    ShLeB387 M sem E G (G, Cfg.one T t (Tree.dagger b a) p o, q) (L, σ, q) := by
  have h := DetThruDone.dagger hW hP hE hI hsem body valid through hsd ha hm
  exact h.thru E G q t T o sub st fit L σ run empty

end SSA.Pool
