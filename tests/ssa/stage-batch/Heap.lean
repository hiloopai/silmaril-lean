module

import Silmaril.SSA.StageBatch.Thms
import Silmaril.SSA.StagePrefix.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import all tests.ssa.«stage-link».Binding

/-! Independent tests of batching in Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageBatch.Example

open Nom SepAlg
open SSA.Pool.StageLink.Binding (D Y S M Code R lib old E F laws pre)
open SSA.V15c66f83.SC.Pool (cfg0)
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev C (X : Type) := Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) X
abbrev y : Y := .num 0
abbrev result : C Y := Cfg.one Tbl.nil 0 (Tree.ret y) emp none

/-- The body counts down by pure feedback before exiting. -/
def count : ℕ → Code (Y ⊕ ℕ)
  | 0 => Tree.ret (.inl y)
  | k + 1 => Tree.ret (.inr k)

theorem done (k : ℕ) : Tree.dagger count k = Tree.ret y := by
  induction k with
  | zero => rw [Tree.dagger_fix, count, Tree.ret_bind]; rfl
  | succ k ih => rw [Tree.dagger_fix, count, Tree.ret_bind]; exact ih

theorem short (m k : ℕ) : Tree.rounds count m (k + m) = Tree.ret (.inr k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Tree.rounds, Nat.add_succ, count, Tree.ret_bind]
    exact ih

theorem fits : FitsAt Std.Fml.sem result emp emp := fitsAt_one (join_emp (emp : Heap ℕ))

theorem sound {L : Env ℕ (Heap ℕ) (Std.Fml ℕ) Y} {q : L.Q} (hq : L.part q = emp) :
    Sound M Std.Fml.sem L (D, result, q) := by
  have supp : Supports (↑D : Set ℕ) (Tree.ret y : Code Y) := by
    intro π _
    rw [Tree.smul_ret]
    rfl
  have safe : SafeRetRev M Std.Fml.sem D (Tree.ret y) emp :=
    Machine.safeD_retRev supp (Set.mem_univ _)
  exact GoodRev.sound (safe.good_one ⟨emp, hq.symm ▸ fits⟩)

theorem libPart : lib.part old = emp := SSA.SC.Pool.stripTok_empty _

theorem tick : (sys M Std.Fml.sem lib).move (D, result, old) true (D, result, old) := by
  have act : lib.move old ∅ ∅ .quiet true old :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ e => nomatch e) rfl pre.libProd, rfl, rfl⟩
  have fit : FitsAt Std.Fml.sem result (lib.part old) emp := libPart.symm ▸ fits
  have h : (sys M Std.Fml.sem lib).move (D, result, old) true
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), result, old) :=
    EMove.mk (part := lib.part) (mv := fun q b n l q' => lib.move q b n l true q')
      fit act (.quiet rfl) ⟨_, fit⟩ (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact h

theorem endless : (sys M Std.Fml.sem lib).Inf (D, result, old) :=
  ⟨(· = (D, result, old)), rfl, by
    rintro _ rfl
    exact ⟨_, _, .refl _, tick, rfl⟩⟩

abbrev real (m : ℕ) :=
  (SSA.Vc314fd3e.SC.Pool.Env.goOn M Std.Fml.sem E F (Tree.go (Tree.rounds count m))).gate
    (fun _ => False)

abbrev entry (m k : ℕ) : Finset ℕ × C (Y ⊕ ℕ) × (real m).Q :=
  (D, Cfg.one Tbl.nil 0 (Tree.rounds count m k) emp none, ((cfg0 S Y, lib.part old, old), false))

/-- The positive batch continuation works with the actual liberal observer.
The initial quiet move, without any preceding step, opens the gate. -/
theorem initial {m : ℕ} (h : 0 < m) (k : ℕ) :
    ∃ v, (sys M Std.Fml.sem (real m)).move (entry m k) true v ∧
      v.2.2.2 = true ∧ (sys M Std.Fml.sem (real m)).Inf v := by
  have hs : Sound M Std.Fml.sem lib (D, Cfg.one Tbl.nil 0 (Tree.dagger count k) emp none, old) := by
    rw [done]; exact sound libPart
  have hm : (sys M Std.Fml.sem lib).move
      (D, Cfg.one Tbl.nil 0 (Tree.dagger count k) emp none, old) true (D, result, old) := by
    rw [done]; exact tick
  obtain ⟨d, σ, x, mark, _, tail⟩ := immediate laws.back.w1 (by decide) hs hm endless m
  have eq := Tree.go_rounds (c := count) h
  unfold Env.loop at mark tail
  rw [← eq] at mark tail
  exact ⟨(d, σ, (x, true)), mark, rfl, tail⟩

/-- Apply the StagePrefix cut in the strict real system. -/
theorem first {m : ℕ} (h : 0 < m) (k : ℕ) :
    let H := real m
    (StagePrefix.before M Std.Fml.sem H).Inf (entry m k) ∨
      ∃ w b v, (StagePrefix.before M Std.Fml.sem H).Reach (entry m k) w ∧
        (sys M Std.Fml.sem H).move w b v ∧ v.2.1.out.dom ≠ w.2.1.out.dom ∧
        (sys M Std.Fml.sem H).Inf v := by
  obtain ⟨_, mark, _, tail⟩ := initial h k
  exact StagePrefix.first_inf (.of_move mark tail)

end
end SSA.Pool.StageBatch.Example
