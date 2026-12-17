module

import Silmaril.SSA.RunContexts.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-!
# Contextual equality for Neel Krishnaswami's N6 fork and join

The hole gets a cell containing zero. The two fillings are N6 and an
immediate return. This tests the domain change from threadwise to run typing.
-/

namespace SSA.RunContexts.Example

open Nom SepAlg Pool SSA.Std Refinement.NaturalOrder
open scoped ProdAlg
noncomputable section

private abbrev holes : ActSig where
  Kind := PUnit
  Arg _ := PUnit
  Ret _ := PUnit

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "M" => Ref.ModelD16.Mt (modelD16 A)
private abbrev Filling (A : Type) [DecidableEq A] [Infinite A] := Fill A (modelD16 A).sig (Fml A) holes
private def cell (l : A) : Part A (Heap A) (Fml A) := (Heap.single l (.num 0), emp)
private def ty (l : A) : HoleTy A (Heap A) (Fml A) holes :=
  ⟨fun _ _ => {cell l}, fun _ _ _ => {z | z.2 = cell l}⟩
private def threaded (l : A) : Filling A := fun _ _ => N6.program l
private def direct : Filling A := fun _ _ => Tree.ret .unit

-- N6 passes the cell to a child that immediately stops. It reads the cell
-- after joining. The child contract only promises that the cell is occupied.
private theorem contextual (l : A) : CtxEq M Fml.sem (ty l) {l} (threaded l) direct := by
  have eq : Fill.EquivR M Fml.sem (ty l) {l} (threaded l) direct := by
    intro k γ D p hd _ _ hp
    obtain rfl : p = cell l := hp
    exact RunCong.Closed.Examples.n6_equiv (hd (Finset.mem_singleton_self l))
  have hs := (RunCong.Closed.Examples.n6_equiv (Finset.mem_singleton_self l)).1.valid.sup
  have hdirect : Fill.HasRuns M Fml.sem (ty l) {l} direct := by
    refine ⟨fun _ π _ _ => Tree.smul_ret π _, ?_⟩
    intro k γ D p _ _ _ hp
    exact ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => hp)
  have hthreaded : Fill.HasRuns M Fml.sem (ty l) {l} (threaded l) := by
    refine ⟨fun _ π hπ _ => hs π hπ, ?_⟩
    intro k γ D p hd hg hn hp
    exact (EquivR.validRuns_iff Heap.w1 (fun _ _ _ _ _ _ h => h) (eq k γ D p hd hg hn hp)).2
      (hdirect.2 k γ D p hd hg hn hp)
  exact ctxEq Heap.w1 (Ref.ModelD16.mt_persAct localActD16 Heap.w1)
    (Ref.ModelD16.mt_equivariant equivariantD16) (Ref.ModelD16.mt_noInvent noInventD16 Heap.w1)
    (fun π φ p hp => Body.sem_smul π φ.body p hp) Designated.SC.Std.mt_not_blocked hthreaded hdirect eq

private def names (l : A) : Finset A := insert l (supp (cell l) ∪ supp (PUnit.unit : PUnit.{1}))

-- The earlier relation requires threadwise safety even before any context is tested.
private theorem excluded (l : A) : ¬ Fill.CtxEqR M Fml.sem (ty l) {l} (threaded l) direct := by
  intro eq
  exact N6.not_safe (l := l) (eq.1.2 .unit .unit (names l) (cell l)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))
    (Finset.subset_union_left.trans (Finset.subset_insert _ _)) rfl)

-- The bare hole is an old closing test. Every disjoint frame works.
private theorem observed (l : A) {f w : Heap A} (hj : Join (Heap.single l (.num 0)) f w) :
    (M).withSched.outPlus (run (St.init (direct .unit .unit).forget)) w =
      some {some (some (Res.mk ∅ (PUnit.unit, w)))} := by
  have ctx : HoledRev M Fml.sem (ty l) (fun r => r .unit .unit) (fun _ => Set.univ)
      (fun _ => ∅) (names l) (cell l) :=
    .hole (join_emp _) rfl (Finset.subset_union_right.trans (Finset.subset_insert _ _))
      (Finset.subset_union_left.trans (Finset.subset_insert _ _)) (fun _ => Set.subset_univ _)
  exact ((contextual l).outPlus (closing ctx)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hj).symm.trans
    (RunCong.Closed.Examples.n6_outPlus hj)

end
end SSA.RunContexts.Example
