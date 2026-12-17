module

import Silmaril.SSA.DeterministicThrough.Thms

/-! Use both spellings of the SC pool API with a caller-supplied endpoint. -/

universe u

namespace SSA.Pool.ThroughClient

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {c c' : Tree (thrSigF A F S).R X}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {K L : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ : Cfg A S W F X}

include hw he hs in
example {x : X} (hi : M.NoInvent) (hx : Supports (↑D : Set A) x) :
    SC.Pool.DetThru M sem D (Tree.ret x) p :=
  SC.Pool.DetThruDone.thru (DetThruDone.ret hw he hs hi hx)

include hw he hs in
example {b : Tree S.R X} (hi : M.NoInvent) (acts : Machine.Acts M.PersAct b)
    (progress : ∀ a w, M.step a w ≠ some ∅) (hb : Supports (↑D : Set A) b)
    (det : M.Det b {p.1}) (sub : D ⊆ K) (st : Start E K T t p o q)
    (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    (run : (sys M sem E).SReach (K, Cfg.one T t b.thrF p o, q) (L, σ, q))
    (empty : σ.pool.dom = ∅) :
    (∃ z r, σ = Cfg.oneRet T t z r o) ∧
    ShLeB387 M sem E K (K, Cfg.one T t b.thrF p o, q) (L, σ, q) := by
  have h := SC.Pool.DetThruDone.thrF hw he hs hi acts progress hb det
  exact ⟨h.clean sub st fit run empty, h.thru E K q t T o sub st fit L σ run empty⟩

end SSA.Pool.ThroughClient
