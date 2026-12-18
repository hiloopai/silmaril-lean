module

import Silmaril.SSA.StageAbsorption.Thms
import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
import all tests.ssa.«stage-absorption».Heap

/-! The real collection and the external liberal join corresponding to
`lazy_move`. A returning peer makes the difference between a value
reader and a tree reader visible in the literal trees of the absorbed configuration. -/

namespace SSA.Pool.StageAbsorption.Example

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_start)
open scoped ProdAlg Pointwise
noncomputable section

local instance : SepAlg P := NomSepAlg.toSepAlg ℕ

private theorem undo : Unret pending.out.dom pending (peer.setThr 0 child emp) := by
  have put : pending.out.val 0 = some (.inr (), emp) := by simp [pending, Cfg.putOut]
  have clear : pending.pool.val 0 = none := by rfl
  have hdom : ∀ s ∈ pending.out.dom, s = 0 := by
    change ∀ s ∈ (insert 0 ∅ : Finset ℕ), s = 0
    simp
  have h := Unret.single put clear hdom
  have undo : pending.dropOut 0 = peer := by
    have he : (pending.dropOut 0).out = FMap.empty := empty
    change Cfg.mk _ _ _ (pending.dropOut 0).out _ = _
    rw [he]
    rfl
  rw [undo] at h
  exact h

private theorem read : PRel (Cont d) NoRes (peer.setThr 0 child emp) both := by
  have none : PRel (Cont d) NoRes (idle Z) (idle ℕ) := ⟨rfl, rfl, MRel.empty, MRel.empty, rfl⟩
  have go : Cont d child (d (.inr ())) := (Tree.ret_bind _ _).symm
  exact (none.setThr 1 go emp).setThr 0 go emp

private theorem fits : FitsAt Std.Fml.sem both emp emp := read.fitsAt (undo.fitsAt fit)

private theorem before : BRel Std.Fml.sem lib d (D, pending, (startState.pool, emp, old)) (D, both, old) := by
  refine ⟨_, _, undo, read, ?_, ?_⟩
  · have sp : Split both both startState.pool :=
      ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, fun _ _ => rfl, fun _ _ => rfl,
        Mix.empty_right _, join_emp _⟩
    have part : lib.part old = emp := SSA.SC.Pool.stripTok_empty _
    apply JRel.mk sp _ _ subset_rfl (Finset.union_subset (Finset.empty_subset _) (Finset.empty_subset _))
    · rw [part]
      exact prod
    · rw [part]
      exact ⟨_, fits⟩
  · change (insert 1 ∅) ∪ (insert 0 ∅) ⊆ D
    decide

private theorem external : LibJoinF M Std.Fml.sem E ∅ 1 (D, both, old) (D, both, .unit) both := by
  have tree : Supports (↑D : Set ℕ) (d (.inr ())) := by
    rw [loops]
    exact fun π _ => Tree.smul_bot π
  have bound : Supports (↑D : Set ℕ) both :=
    Cfg.supports_setThr (Cfg.supports_setThr (hi _) (by simp [D]) tree hp) (by simp [D]) tree hp
  exact libJoinF_start h.w1 h.equiv h.noInv h.pers h.semEq (Finset.empty_subset _)
    ⟨h.named.mono (Finset.empty_subset _), bound, fun _ _ => rfl⟩ ⟨_, fits⟩

/-- The merged relations separate both IDs, including the one in the round outbox. -/
theorem separation : StageLink.Apart pending old ∧ StageLink.Apart after x.env :=
  ⟨apart before external.base, apart (matched_move before fit event mv fit' empty).2.2 external.base⟩

/-- The real continuation consumes the same labeled result. -/
theorem real_move :
    (sys M Std.Fml.sem (lib.resume M Std.Fml.sem d (fun q => F q.env))).move
      (D, pending, (startState.pool, emp, old)) false
      (D ∪ supp (𝔸 := ℕ) (emp : P).1, after, (Cfg.one Tbl.nil 0 (d (.inr ())) emp none, LzSt.shown x, old)) :=
  (matched_move before fit event mv fit' empty).2.1

/-- The observer takes a real surviving thread. No value reader, even one
without equivariance, yields the same target. The external state keeps D. -/
theorem absorption :
    ∃ q : lib.Q, BackAt M Std.Fml.sem E F d bs D₁ after x q ∧
      q.pool.pool.val 1 = some (⊥, emp) ∧ 3 ∈ q.free ∧
      (∀ j : Finset ℕ, LibJoinF M Std.Fml.sem E ∅ 1 (K ∪ j, Cfg.one Tbl.nil 0 ⊥ emp none, q)
        (D, both, .unit) both) ∧
      ∀ fz : Z → ℕ, ¬ LzBackT M Std.Fml.sem E F fz bs ⟨∅⟩ D₁ after (LzSt.shown x) x K
        ((bdPerm bs • x.pool).withTbl after.toTbl) q := by
  obtain ⟨q, receipt, -, -, free, joined⟩ :=
    absorb h (fun _ _ _ hf => hf) pre before external fit cont mv fit' empty
      (by decide) pr
  have peer : after.pool.val 1 = some (child, emp) := rfl
  have oldNone : x.env.pool.pool.val 1 = none := rfl
  refine ⟨q, receipt, ?_, ?_, ?_, ?_⟩
  · rw [receipt.children 1, oldNone, peer]
    change some (Tree.bind child d, emp) = _
    rw [Tree.ret_bind, loops]
  · rw [free]
    apply Finset.mem_union_right
    apply Finset.mem_sdiff.mpr
    refine ⟨by decide, ?_⟩
    change 3 ∉ D ∪ B ∪ supp (emp : Heap ℕ)
    rw [supp_emp, Finset.union_empty]
    decide
  · intro j
    rw [← loops]
    exact joined (K ∪ j) Finset.subset_union_left
  · intro fz eq
    have ids : Disjoint after.pool.dom x.env.pool.pool.dom :=
      (separation.2.mono_left Finset.subset_union_left).mono_right
        (Finset.subset_union_left.trans Finset.subset_union_left)
    have literal := (receipt.matches_iff fz ids).mp eq 1 _ _ peer
    rw [Tree.ret_bind, Tree.ret_bind, loops] at literal
    exact Tree.bot_ne_ret _ literal

/-- One observer witnesses both the renamed lazy thread, which returns 3,
and the public join, whose selected thread is bottom. -/
theorem linked :
    ∃ q : lib.Q, ∀ av : Finset ℕ, ∃ j : Finset ℕ, Disjoint j (av ∪ K) ∧
      Known lib (K ∪ j) (Cfg.one Tbl.nil 0 (Tree.ret 3 : Code ℕ) emp none) q ∧
      LibJoinF M Std.Fml.sem E ∅ 1 (K ∪ j, Cfg.one Tbl.nil 0 ⊥ emp none, q)
        (D, both, .unit) both := by
  obtain ⟨q, -, -, all⟩ := link original ignored invariant h (fun _ _ _ hf => hf) pre
    before external fit cont mv fit' empty (by decide) pr
  refine ⟨q, fun av => ?_⟩
  obtain ⟨w, j, avoid, -, -, -, -, target, known, joined⟩ := all av
  obtain ⟨-, u, -, pool⟩ := collected cont
  have val := congrArg (fun s : C ℕ => s.pool.val 0) pool
  change some (Tree.ret 2, emp) = some (u, emp) at val
  have eq : Tree.ret 2 = u := congrArg Prod.fst (Option.some.inj val)
  have renamed : (bdPerm bs • x.pool).withTbl after.toTbl = Cfg.one Tbl.nil 0 (Tree.ret 3 : Code ℕ) emp none := by
    rw [pool, ← eq, Cfg.smul_one, Tree.smul_ret, NomSepAlg.smul_emp]
    rfl
  rw [← target, renamed] at known
  refine ⟨j, avoid, known, ?_⟩
  rw [← loops]
  exact joined

end
end SSA.Pool.StageAbsorption.Example
