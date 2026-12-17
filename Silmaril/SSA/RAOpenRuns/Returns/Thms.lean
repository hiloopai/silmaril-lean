module

public import Silmaril.SSA.RAOpenRuns.Returns.Defs
public import Silmaril.SSA.RAOpenRuns.Order.Thms
import Silmaril.Proofs.SSA.RAOpenRuns.Returns

/-!
# Returned views in open RA pools

An open analogue of the closed exit guarantees proposed by Neel
Krishnaswami in *ssa-v2*, `notes/concurrent/total-runs.md` §5.2.
See `docs/ssa/ssa-v2/comparisons/ra-open-runs.md`.
-/

public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{0}} [∀ k, Nominal A (S.Ret k)] [∀ k, Nominal A (S.Arg k)] [NomSepAlg A Mem]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {R : Over M Mem}
  {E : Pool.Env A W F X} {C : Plan S E} {u v : State S E Mem} {V : RA.View A}

/-- A lower bound for all workers and pending returns survives arbitrary
interleavings. This uses neither validity nor currency. -/
theorem ViewBound.reach (hv : ViewBound V u.1.2.1 u.2) (run : (system R sem E C).Reach u v) :
    ViewBound V v.1.2.1 v.2 :=
  Proofs.bound_reach hv run

variable {σ : Cfg A S W F X} {h h' : History A Mem} {t : A}
variable {T : Tbl A W F} {p p' : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X}
  {D D' s : Finset A} {q q' : E.Q} {i : A} {x : X} [Nominal A X] [MulAction (FinPerm A) E.Q]
  {Sp : Finset A → Set (Part A W F)} {Post : Finset A → Set (X × Part A W F)}

/-- In every reachable state of a valid singleton, each uncollected
return is the initial worker's and meets its post at the reached
name set. The saved view extends the initial worker view and is
current on the native part erasing to the returned memory. -/
theorem outbox_post (hc : Compatible M E C) (hv : ValidRuns M sem Post Sp s c p) (hd : s ⊆ D)
    (hk : Start E D T t p o q) (hs : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hu : Current R D (Cfg.one T t c p o) (E.part q) h)
    (run : (system R sem E C).Reach ((D, Cfg.one T t c p o, q), h) ((D', σ, q'), h'))
    (ho : σ.out.val i = some (x, p')) :
    i = t ∧ (x, p') ∈ Post D' ∧ h.view (.thr t) ≤ h'.view (.out i) ∧
      R.CurAt (h'.view (.out i)) p'.1 h'.mem :=
  Proofs.outbox_post hc hv hd hk hs hf hu run ho

end SSA.RAOpenRuns
