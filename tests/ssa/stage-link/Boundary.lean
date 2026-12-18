module

import Silmaril.SSA.StageLink.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
import all tests.ssa.«stage-link».Suffix
import all tests.ssa.«stage-link».Binding

/-! Separation through a collection and a public return in Neel Krishnaswami's
heap model. The negative control compares predicates on a state, without
claiming that a clash is reachable from a separated start. -/

namespace SSA.Pool.StageLink.Binding

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

private theorem separate : Apart pending old :=
  Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩, Finset.disjoint_empty_right _⟩

theorem collectApart : Apart cleared after.env :=
  Apart.move separate pre collectMove

def repeatRound (b : Unit) : Code Z := Tree.ret (.inr b)
abbrev publicRound := Cfg.one cleared.toTbl 0 (repeatRound ()) emp none

/-- The marked suffix and the restarted round have the same observer and
enlarged reservation. The split simulation starts even though these bodies
have different behavior. The new public round can return and keep separation. -/
theorem reenter (av : Finset ℕ) :
    ∃ (k j : Finset ℕ) (a : ℕ) (q : lib.Q),
      Disjoint j (av ∪ k) ∧
      Infs M Std.Fml.sem lib (k ∪ j) (Cfg.one cleared.toTbl 0 (Tree.dagger body a) emp none) q ∧
      PreStart M Std.Fml.sem E ∅ (Rs ∅ J body read) F (k ∪ j) publicRound (lib.part q) q (k ∪ j) ∧
      SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem E Heap.dom ∅ (Rs ∅ J body read) F
        (Sum.map id read) (Tree.go body) 1 [] ⟨∅⟩ (LzSt.start S Y (lib.part q) q (k ∪ j))
        (k ∪ j, Cfg.one cleared.toTbl 0 (body a) emp none, (old.pool, lib.part q, q))
        (k ∪ j, Cfg.one cleared.toTbl 0 (Tree.bind (body a) (Tree.rmap read)) emp none,
          .inl (LzSt.start S Y (lib.part q) q (k ∪ j))) ∧
      ∃ v, (sys M Std.Fml.sem L).step
        (k ∪ j, publicRound, .inl (LzSt.start S Y (lib.part q) q (k ∪ j))) v ∧
        0 ∈ v.2.1.out.dom ∧ Apart v.2.1 q := by
  have map : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) repeatRound := fun π _ x => Tree.smul_ret π _
  obtain ⟨k, q, _, _, all⟩ :=
    feedback subset_rfl hc ht map hj laws.back pre separate fit cont mv ⟨_, fitAfter⟩ fresh
      marked (fun _ h => valid h)
  obtain ⟨a, j, hd, _, _, _, inf, start, apart, stage, fwd⟩ := all av
  obtain ⟨w, fits⟩ := stage.fit
  have hw : FitsAt Std.Fml.sem publicRound (lib.part q) w := fitsAt_one_cast fits
  let x := LzSt.start S Y (lib.part q) q (k ∪ j)
  have part : L.part (.inl x) = lib.part q := LzSt.shown_start _ _ _
  have hret : publicRound.pool.val 0 = some (Tree.ret (.inr ()), emp) := FMap.val_single_self _ _
  have step : (sys M Std.Fml.sem L).step (k ∪ j, publicRound, .inl x)
      (k ∪ j ∪ ∅ ∪ supp w.1, (publicRound.dropThr 0).putOut 0 (.inr ()) emp, .inl x) :=
    EStep.mk (part.symm ▸ hw) (.ret hret) (Finset.disjoint_empty_left _)
  refine ⟨k, j, a, q, hd, inf, start, fwd, _, step, ?_, Apart.step apart start step⟩
  exact Finset.mem_insert_self ..

-- The round's result ID 0 is also listed as privately allocated.
abbrev clash : lib.Q := { old with priv := D }

/-- `PreStart` and `PreOut` alone allow a returned ID in the old private set. -/
theorem weaker :
    PreStart M Std.Fml.sem E ∅ (Rs ∅ J body read) F D pending emp clash D ∧
    PreOut pending clash ∧ ¬ Apart pending clash := by
  have state : Supports (↑D : Set ℕ) clash := by
    obtain ⟨pool, prod, env, free, -⟩ := LibSt.supports_iff.mp pre.seen.2.2.1
    exact LibSt.supports_iff.mpr ⟨pool, prod, env, free, subset_rfl⟩
  have bound : Supports (↑D : Set ℕ) (LzSt.start S Y (emp : R) clash D) := by
    obtain ⟨pool, prod, _, wait, priv, bs, sn, park⟩ :=
      LzSt.supports_iff.mp (supports_lzOf pre.known.state)
    exact LzSt.supports_iff.mpr ⟨pool, prod, state, wait, priv, bs, sn, park⟩
  refine ⟨?_, Finset.disjoint_empty_left _, ?_⟩
  · refine
      { pre with
        known := ⟨pre.known.env, knownPool, fun π h => congrArg Sum.inl (bound π h)⟩
        seen := ⟨subset_rfl, Finset.empty_subset _, state, empD⟩
        libPrivThr := Finset.disjoint_empty_right _
        libOld := ⟨Finset.union_subset (Finset.empty_subset _) (Finset.empty_subset _), pre.libOld.2⟩
        oldTok := ?_ }
    intro w hw
    rw [hw.prod.func fit.prod, tkn_emp]
    exact Finset.disjoint_empty_left _
  · intro h
    have out : 0 ∈ pending.out.dom := Finset.mem_insert_self ..
    exact Finset.disjoint_left.mp h (Finset.mem_union_right _ out)
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))

end
end SSA.Pool.StageLink.Binding
