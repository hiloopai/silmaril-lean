module

import Silmaril.SSA.StageBatch.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-batch».Heap

/-! Independent tests of batching in Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageBatch.Example

open Nom SepAlg
open SSA.Pool.StageLink.Binding (D Y S M R laws)
open SSA.V15c66f83.SC.Pool (cfg0)
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open SSA.V15c66f83.SC.Pool (bigJoin_cfg0)
open SSA.SC.Pool (LibSt)

/-- The underlying observer demands a result before it will tick. -/
abbrev demand : Env ℕ (Heap ℕ) (Std.Fml ℕ) Y where
  Q := Y
  part _ := emp
  move q b n l acc q' :=
    b = ∅ ∧ n = ∅ ∧ acc = true ∧ q' = .num 1 ∧
    ((q = .num 0 ∧ l = .cont 0 y emp none) ∨ (q = .num 1 ∧ l = .quiet))

abbrev watch := SSA.SC.Pool.Env.liberal M Std.Fml.sem demand (fun _ => False)
abbrev wait : watch.Q := LibSt.start S Y emp (.num 0)
abbrev active : watch.Q := LibSt.start S Y emp (.num 1)
abbrev sent := (result.dropThr 0).putOut 0 y emp
abbrev empty := (sent.dropOut 0).dropTok 0

theorem waitPart : watch.part wait = emp := SSA.SC.Pool.stripTok_empty _
theorem activePart : watch.part active = emp := SSA.SC.Pool.stripTok_empty _

private theorem sentFit : FitsAt Std.Fml.sem sent emp emp := by
  refine ⟨?_, fits.agree, fits.good, Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [sent, result, Cfg.slots, Cfg.one, Cfg.putOut, Cfg.dropThr, Tbl.nil, tokOne] at hi
  rcases hi with rfl | rfl | rfl <;> rfl

private theorem emptyFit : FitsAt Std.Fml.sem empty emp emp := by
  refine ⟨?_, fits.agree, fits.good, Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [empty, sent, result, Cfg.slots, Cfg.one, Cfg.putOut, Cfg.dropThr, Cfg.dropOut, Cfg.dropTok,
    Tbl.nil, tokOne] at hi
  rcases hi with rfl | rfl <;> rfl

theorem send : (sys M Std.Fml.sem watch).step (D, result, wait) (D, sent, wait) := by
  have hs : (sys M Std.Fml.sem watch).step (D, result, wait)
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), sent, wait) :=
    EStep.mk (M := M) (part := watch.part) (q := wait) (z := (emp : R))
      (waitPart.symm ▸ fits) (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at hs
  exact hs

theorem collect : (sys M Std.Fml.sem watch).move (D, sent, wait) true (D, empty, active) := by
  have act : watch.move wait ∅ ∅ (.cont 0 y emp none) true active :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ (fun _ e => nomatch e)
      ⟨emp, join_emp _, join_emp _⟩ (bigJoin_cfg0 _), rfl, rfl⟩
  have mv : Move Std.Fml.sem sent (watch.part wait) (.cont 0 y emp none) empty (watch.part active) := by
    rw [waitPart, activePart]
    exact .cont (by simp [sent, Cfg.putOut]) (join_emp _) (join_emp _)
  have h : (sys M Std.Fml.sem watch).move (D, sent, wait) true
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), empty, active) :=
    EMove.mk (part := watch.part) (z := (emp : R)) (mv := fun q b n l q' => watch.move q b n l true q')
      (waitPart.symm ▸ sentFit) act mv ⟨emp, activePart.symm ▸ emptyFit⟩ (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact h

theorem repeated : (sys M Std.Fml.sem watch).Inf (D, empty, active) := by
  have act : watch.move active ∅ ∅ .quiet true active :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩ (fun _ e => nomatch e) rfl (bigJoin_cfg0 _),
      rfl, rfl⟩
  have fit : FitsAt Std.Fml.sem empty (watch.part active) emp := activePart.symm ▸ emptyFit
  have h : (sys M Std.Fml.sem watch).move (D, empty, active) true
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), empty, active) :=
    EMove.mk (part := watch.part) (z := (emp : R)) (mv := fun q b n l q' => watch.move q b n l true q')
      fit act (.quiet rfl) ⟨_, fit⟩ (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact ⟨(· = (D, empty, active)), rfl, by
    rintro _ rfl
    exact ⟨_, _, .refl _, h, rfl⟩⟩

abbrev gated := watch.loop M Std.Fml.sem count (fun _ => False)
abbrev batch (m k : ℕ) : Finset ℕ × C (Y ⊕ ℕ) × gated.Q :=
  (D, Cfg.one Tbl.nil 0 (Tree.rounds count m k) emp none, ((cfg0 S Y, watch.part wait, wait), false))

theorem large (k : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ m, n ≤ m →
    (sys M Std.Fml.sem gated).Inf (batch m k) := by
  have hs : Sound M Std.Fml.sem watch (D, Cfg.one Tbl.nil 0 (Tree.dagger count k) emp none, wait) := by
    rw [done]; exact sound waitPart
  have hi : (sys M Std.Fml.sem watch).Inf (D, Cfg.one Tbl.nil 0 (Tree.dagger count k) emp none, wait) := by
    rw [done]; exact .of_reach (.step send) (.of_move collect repeated)
  exact eventually_inf laws.back.w1 (by decide) hs hi

end
end SSA.Pool.StageBatch.Example
