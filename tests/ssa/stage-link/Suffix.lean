module

import Silmaril.SSA.StageLink.Thms
import all tests.ssa.«stage-link».Binding

/-! The suffix premises are inhabited after an actual lazy system move.
The observer can mark quiet moves. The round pool has no peers. -/

namespace SSA.Pool.StageLink.Binding

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev L := Env.lazyOf M Std.Fml.sem E ∅ (Rs ∅ J body read) F
abbrev src : Finset ℕ × Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Z × L.Q := (D₁, cleared, .inl after)

private theorem fit : FitsAt Std.Fml.sem pending emp emp := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩,
    ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩,
    Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [pending, Cfg.slots, Cfg.putOut, Tbl.nil] at hi
  rcases hi with rfl | rfl | rfl <;> rfl

private theorem fitAfter : FitsAt Std.Fml.sem cleared (LzSt.shown after) emp := by
  rw [shown]
  refine ⟨?_, fit.agree, fit.good, Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [cleared, pending, Cfg.slots, Cfg.dropOut, Cfg.dropTok, Cfg.putOut, Tbl.nil] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem fresh : Disjoint B (D ∪ supp (𝔸 := ℕ) (emp : R).1) := by
  change Disjoint B (D ∪ supp (emp : Heap ℕ))
  rw [supp_emp, Finset.union_empty]
  decide

/-- The observer collects a pending result by an unmarked move. -/
theorem collectMove : (sys M Std.Fml.sem L).move (D, pending, .inl before) false src := by
  have sub : label.names ⊆ D := mv.given_subset knownPool
  have per : L.move (.inl before) B B label false (.inl after) := by
    refine ⟨.inl ⟨cont, by simp, Finset.disjoint_empty_right _⟩, Finset.disjoint_empty_right _,
      ?_, Finset.subset_union_right.trans Finset.subset_union_left, fun _ _ e => (nomatch e)⟩
    change Disjoint label.names (∅ ∪ B)
    rw [Finset.empty_union]
    exact (by decide : Disjoint D B).mono_left sub
  have entry : L.part (.inl before) = emp := LzSt.shown_start _ _ _
  exact EMove.mk (entry.symm ▸ fit) per (entry.symm ▸ mv) ⟨_, fitAfter⟩ fresh

/-- Marked quiet moves can repeat without running the newly resumed thread. -/
theorem marked : (sys M Std.Fml.sem L).Inf src := by
  have base : lib.move old ∅ ∅ .quiet true old :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ e => nomatch e) rfl pre.libProd, rfl, rfl⟩
  obtain ⟨-, _, _, _, _, _, _, _, _, _, prod, -⟩ := LzThr.cont_start cont
  have per : L.move (.inl after) ∅ ∅ .quiet true (.inl after) := by
    refine ⟨.inr (.inr ⟨.quiet, .quiet, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩),
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.empty_subset _,
      fun _ _ e => (nomatch e)⟩
    · exact .env base (fun _ e => nomatch e) rfl prod
    · change after.seen = after.seen ∪ ∅ ∪ ∅
      rw [Finset.union_empty, Finset.union_empty]
  have loop : (sys M Std.Fml.sem L).move src true (D₁ ∪ ∅ ∪ supp (emp : Heap ℕ), cleared, .inl after) :=
    EMove.mk (part := L.part) (q := .inl after) (q' := .inl after) fitAfter per (.quiet rfl)
      ⟨_, fitAfter⟩ (Finset.disjoint_empty_left _)
  simp only [supp_emp, Finset.union_empty] at loop
  refine ⟨(· = src), rfl, ?_⟩
  rintro _ rfl
  exact ⟨src, src, .refl _, loop, rfl⟩

private theorem valid {v} (h : (sys M Std.Fml.sem L).Reach src v) :
    v.2.1.out = FMap.empty ∧ SafeActs M v.2.1 := by
  have maps : v.2.1.pool = FMap.empty ∧ v.2.1.out = FMap.empty := by
    induction h with
    | refl =>
      refine ⟨rfl, FMap.ext_val (funext fun a => ?_)⟩
      by_cases e : a = 0 <;> simp [cleared, pending, Cfg.dropOut, Cfg.dropTok, Cfg.putOut, e]
    | tail _ tr ih =>
      rcases tr with step | ⟨_, move⟩
      · cases step with
        | mk _ st _ =>
          have bad := st.mem_pool
          rw [ih.1] at bad
          exact (Finset.notMem_empty _ bad).elim
      · cases move with
        | mk _ _ m _ _ =>
          cases m with
          | quiet => exact ih
          | node => exact ih
          | cont out _ _ => rw [ih.2] at out; cases out
  refine ⟨maps.2, ?_⟩
  intro t k a κ p ht
  rw [maps.1] at ht
  cases ht

/-- Transport the suffix with a single prophecy for all avoidance sets.
The theorem chooses its own prophecy, independently of the example swap. -/
theorem transfer :
    ∃ (pairs : List (ℕ × ℕ)) (q : lib.Q), PrAt pairs after ∧
      ∀ av : Finset ℕ, ∃ (a : ℕ) (j : Finset ℕ),
        let k := D₁ ∪ (pairs.map Prod.snd).toFinset
        Disjoint j (av ∪ k) ∧ (a, emp) ∈ J (k ∪ j) ∧
          Infs M Std.Fml.sem lib (k ∪ j) (Cfg.one cleared.toTbl 0 (Tree.dagger body a) emp none) q := by
  obtain ⟨pairs, q, pr, _, _, _, _, _, _, h⟩ :=
    link_inf hc ht hj laws.back pre (Finset.disjoint_empty_left _) fit cont mv ⟨_, fitAfter⟩ fresh
      marked (fun _ h => valid h)
  refine ⟨pairs, q, pr, fun av => ?_⟩
  obtain ⟨z, j, hd, _, _, hm, he, _, _, hi⟩ := h av
  cases z with
  | inl y => cases he
  | inr a => exact ⟨a, j, hd, hm, hi⟩

end
end SSA.Pool.StageLink.Binding
