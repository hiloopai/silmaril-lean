module

import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms

/-! Silmaril clients of Neel Krishnaswami's pool rank proof in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.PoolTotDivClient

open Nom Pool
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D D' : Finset A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}
  {Q : PostT A W F X} {Sp : PostP A W F} {m : WithTop ℕ} {O : Finset ℕ}
  {E : Pool.Env A W F X} (T : Tbl A W F) (t : A) (o : Option F) (q q' : E.Q)

-- The prefix may create multiple threads and move the observer.
example (hs : M.SafeDTotRev True sem lvl Q Sp D c p m O) (sub : D ⊆ D')
    {K : Finset A} {σ : Cfg A S W F X}
    (hr : (sys M sem E).Reach (D', Cfg.one T t c p o, q) (K, σ, q')) :
    ¬ (sys M sem E).Div (K, σ, q') :=
  fun bad => Machine.SafeDTot.not_divAt hs sub T t o q q' ⟨K, σ, hr, bad⟩

-- Instantiate the rank premise from the return clause, with no hypothesis about the observer.
example (x : X) (hs : Supports (↑D : Set A) x) :
    ¬ DivAt M sem E D (Cfg.one T t (Tree.ret x) p o) q q' := by
  have total : M.SafeDTotRev True sem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅)
      D (Tree.ret x) p ⊤ ∅ :=
    Machine.safeDTot_retRev (Tree.supports_ret_iff.mpr hs) trivial
  exact total.not_divAt (Finset.Subset.refl D) T t o q q'

-- The original SC spellings resolve without any historical predicate conversions.
example {u u' : Finset A × Cfg A S W F X × E.Q} {Rk : A → Ordinal.{u}}
    (h : SC.Pool.GoodTot M sem lvl u.1 u.2.1 Rk) (hr : (sys M sem E).Reach u u') :
    ¬ (sys M sem E).Div u' :=
  let ⟨_, h'⟩ := SC.Pool.GoodTot.reach hr h
  SC.Pool.GoodTot.not_div h'

end SSA.PoolTotDivClient
