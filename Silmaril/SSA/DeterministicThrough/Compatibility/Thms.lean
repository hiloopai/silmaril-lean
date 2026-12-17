module

public import Silmaril.SSA.DeterministicThrough.Inductive.Thms
public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThru.Thms

/-! Identify Neel Krishnaswami's completed singleton and revised predicate.
See `lean/SSA/SC/Thread/DetThru.lean` at `54a6cc9d1e617a33fcd017ce324b6fc3eac4483d`
and the [notice](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section

universe u

namespace SSA.V54a6cc9d.SC.Pool

open Nom
open _root_.SSA.Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F]

/-- Recording the return by dropping the thread and writing its outbox
is exactly the singleton return with the original table and token. -/
theorem Cfg.done_eq_oneRet (T : Tbl A W F) (t : A) (z : X) (r : Part A W F) (o : Option F) :
    Cfg.done (S := S) T t z r o = Cfg.oneRet T t z r o :=
  Cfg.one_dropThr_putOut T t (Tree.ret z) r r o z

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A}
  {c : Tree (thrSigF A F S).R X} {p : Part A W F}

/-- The author's Lean predicate is equivalent to the revised §7.14 condition
at all machines, environments and result types. -/
theorem DetThru.iff_done : DetThru M sem D c p ↔ SSA.Pool.DetThruDone M sem D c p := by
  simp only [DetThru, SSA.Pool.DetThruDone, Cfg.done_eq_oneRet]

/-- The authored condition entails the earlier all-endpoints formulation. -/
theorem DetThru.thru (h : DetThru M sem D c p) : SSA.Pool.DetThru M sem D c p :=
  (DetThru.iff_done.mp h).thru

/-- (T6) Inductive determinacy entails the author's exact Lean predicate. -/
theorem DetThru.of_inductive (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (hi : M.NoInvent) (hm : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hc : Supports (↑D : Set A) c) (det : V4b3f8f5b.SC.Pool.DetR M sem D c p) :
    DetThru M sem D c p :=
  DetThru.iff_done.mpr (SSA.Pool.DetThruDone.of_detR hw he hs hi hm h0 hc det)

end SSA.V54a6cc9d.SC.Pool
