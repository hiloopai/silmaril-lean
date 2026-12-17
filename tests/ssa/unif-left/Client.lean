module

import Silmaril.SSA.KrishnaswamiUnifLeft.Thms

/-! Silmaril clients of Neel Krishnaswami's finite-departure rule (F0). -/

namespace SSA.FiniteDepartureExample

open Nom Pool
universe u

variable {N W Fml A A' Y : Type u} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  [Nominal N Fml] [Nominal N A] [Nominal N A'] [Nominal N Y]
  {S : ActSig.{u}} [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : Fml → Set (Part N W Fml)}
  {J : Finset N → Set (A × Part N W Fml)} {J' : Finset N → Set (A' × Part N W Fml)}
  {c : A → Tree (thrSigF N Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF N Fml S).R (Y ⊕ A')} {τ : A → A'}
  {sd D : Finset N} {a : A} {p : Part N W Fml}
  {E : Pool.Env N W Fml Y} [MulAction (FinPerm N) E.Q] {T : Tbl N W Fml}
  {t : N} {o : Option Fml} {q : E.Q}

variable (H : UnifHypR M sem J J' sd c c' τ)
  (body : ∀ B x r, sd ⊆ B →
    Supports (↑B : Set N) (Tree.ret x : Tree (thrSigF N Fml S).R A) → (x, r) ∈ J B →
    LeRet M sem B (Tree.bind (c x) (Tree.rmap τ)) (c' (τ x)) r)
  (hs : sd ⊆ D) (ha : Supports (↑D : Set N) (Tree.ret a : Tree (thrSigF N Fml S).R A))
  (hm : (a, p) ∈ J D) (hk : Start E D T t p o q)
  (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
  (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q)

include H body hs ha hm hk hf

/-- A finite certificate suffices when the suffix repeats. The cycle
runs from `v` to `w` and closes with a marked environment move. -/
theorem markedCycleAfterDeparture
    {v w : Finset N × Cfg N S W Fml Y × E.Q}
    (prefixRun : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) v)
    (absent : t ∉ v.2.1.pool.dom) (segment : (sys M sem E).Reach v w)
    (back : (sys M sem E).move w true v) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  apply SC.Pool.LeRet.unif_infs_of_left H body hs ha hm Finset.Subset.rfl hk hf prefixRun absent
  refine ⟨(· = v), rfl, ?_⟩
  rintro _ rfl
  exact ⟨w, _, segment, back, rfl⟩

include hi

/-- If reachable marked moves land outside the principal thread's lifetime,
one unfolding supplies both the departure witness and an infinite suffix. -/
theorem marksAfterDeparture
    (marks : ∀ u v, (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u →
      (sys M sem E).move u true v → t ∉ v.2.1.pool.dom) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  obtain ⟨u, v, hr, move, more⟩ := Sys.Inf.unfold hi
  exact SC.Pool.LeRet.unif_infs_of_left H body hs ha hm Finset.Subset.rfl hk hf
    (hr.trans (Sys.Reach.move move)) (marks u v hr move) more

/-- Any failure to transfer this observation must admit a source execution
with infinitely many marked moves even when departure is disabled. -/
theorem persistentOfFailure
    (noTarget : ¬ Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q) :
    ((sys M sem E).into fun u => t ∈ u.2.1.pool.dom).Inf
      (D, Cfg.one T t (Tree.dagger c a) p o, q) :=
  (SC.Pool.LeRet.unif_infs_split H body hs ha hm Finset.Subset.rfl hk hf hi).resolve_left noTarget

end SSA.FiniteDepartureExample
