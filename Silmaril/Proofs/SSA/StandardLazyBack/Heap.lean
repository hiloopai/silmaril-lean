module

public import Silmaril.SSA.StandardLazyBack.Heap.Defs
import Silmaril.SSA.KrishnaswamiPoolSides.Std.TokNamed.Thms

/-! Independent Silmaril proofs for Neel Krishnaswami's standard SC heap. -/

public section

namespace SSA.StandardLazyBack.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem ownAct_of_local {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A S (Heap A)} {a : S.Act} {w w' : Heap A} {B : Finset A} {b : S.Ret a.kind}
    (locality : M.LocalAct a) (step : M.ActStep a w B b w') : w'.dom ⊆ w.dom ∪ B := by
  intro l hl
  by_contra hn
  have hw : l ∉ w.dom := fun h => hn (Finset.mem_union_left _ h)
  have hB : l ∉ B := fun h => hn (Finset.mem_union_right _ h)
  let g := Heap.single l (.num 0)
  have hj : Join w g (w.union g) :=
    Heap.join_iff.mpr ⟨by simpa [g] using hw, rfl⟩
  obtain ⟨O, hs, ho, sub, _⟩ := step
  -- ActStep does not require B to avoid the argument. Change the representative,
  -- fixing the public output (in particular l) while making the binders fresh.
  obtain ⟨π, fixes, fresh⟩ := exists_fresh_perm B (supp (b, w') \ B)
    (supp a ∪ supp w ∪ supp g) (Finset.disjoint_left.mpr fun _ i j => (Finset.mem_sdiff.mp j).2 i)
  have fixL : π l = l := fixes l (Finset.mem_sdiff.mpr ⟨by
    rw [supp_prod]
    exact Finset.mem_union_right _ (Heap.dom_subset_supp _ hl), hB⟩)
  have hrep : Res.mk (B.map π.toEmbedding) (π • b, π • w') = Res.mk B (b, w') :=
    (Res.smul_mk π B (b, w')).symm.trans (Res.supports_mk B (b, w') π fixes)
  have hsub : B.map π.toEmbedding ⊆ supp (π • (b, w')) :=
    fun _ hi => mem_supp_smul.mpr (sub (mem_map_perm.mp hi))
  obtain ⟨haw, hg⟩ := Finset.disjoint_union_right.mp fresh
  obtain ⟨ha, hin⟩ := Finset.disjoint_union_right.mp haw
  obtain ⟨_, _, joined, _⟩ := locality.move (by rw [hs]; exact Option.some_ne_none _)
    (join_emp w) hs (hrep.symm ▸ ho) hsub ha hin (join_emp (π • w')) hj hg
  have owns : l ∈ (π • w').dom := by
    rw [Heap.smul_dom]
    exact Finset.mem_map.mpr ⟨l, hl, fixL⟩
  exact Finset.disjoint_left.mp (Heap.join_iff.mp joined).1 owns (by simp [g])

theorem ownAct {a : (Std.modelD16 A).sig.Act} {w w' : Heap A} {B : Finset A}
    {b : (Std.modelD16 A).sig.Ret a.kind} (step : (Std.modelD16 A).Mt.ActStep a w B b w') :
    w'.dom ⊆ w.dom ∪ B :=
  ownAct_of_local (Ref.ModelD16.mt_localAct Std.localActD16 Heap.w1 a) step

theorem backHyp {Y Z : Type} [Nominal A Y] [Nominal A Z]
    {E : Pool.Env A (Heap A) (Std.Fml A) Y} [MulAction (FinPerm A) E.Q]
    {G : Finset A} {fz : Z → Y} (named : E.Named G)
    (equiv : ∀ (π : FinPerm A) z, fz (π • z) = π • fz z) :
    V292a0645.SC.Pool.BackHyp (Std.modelD16 A).Mt Std.Fml.sem E fz Heap.dom G where
  w1 := Heap.w1
  pers := Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1
  loc := Ref.ModelD16.mt_localAct Std.localActD16 Heap.w1
  noInv := Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1
  equiv := Ref.ModelD16.mt_equivariant Std.equivariantD16
  semEq := (Std.thrD16 A).sem_smul
  fzEq := equiv
  valSwap := Std.heap_valSwap
  ownEq := Heap.smul_dom
  ownSupp := Heap.dom_subset_supp
  ownSub := fun _ _ _ hj _ hi => mem_dom_left hj hi
  ownJoin := fun _ _ _ hj => (Heap.join_dom hj).subset
  ownAct := fun _ _ _ _ _ h => ownAct h
  tokNamed := Std.tokNamed A
  tokSame := SC.Std.tokSame A
  named := named

end SSA.StandardLazyBack.Proofs
