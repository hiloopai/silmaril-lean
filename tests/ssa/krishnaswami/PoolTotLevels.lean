module

import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! Independent Silmaril client of Neel Krishnaswami's X4.
See `docs/ssa/ssa-v2/comparisons/krishnaswami-pool-levels.md`. -/

namespace SSA.LevelsClient

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg

noncomputable section

private abbrev M := (model ℕ).Mt
private abbrev F := (thr ℕ).Fml
private abbrev sem := (thr ℕ).sem
private abbrev PartN := Part ℕ (Heap ℕ) F
private abbrev Tab := Tbl ℕ (Heap ℕ) F
private abbrev Code := Tree (thrSigF ℕ F (model ℕ).sig).R PUnit
local instance : SepAlg PartN := NomSepAlg.toSepAlg ℕ

private abbrev blank (n : ℕ) : F := ⟨.emp, n⟩
private abbrev ret : Code := Tree.ret .unit
private abbrev test : Code := SC.Pool.ar2 1 2 ret
private abbrev still := Pool.Env.still PUnit (emp : PartN)

private theorem extend {T : Tab} {p p' : PartN} {a n : ℕ}
    (fit : Fits sem (Cfg.one T 0 test p none) emp) (fresh : T.lk.val a = none)
    (j : Join p (cell (Heap ℕ) a (LCell.full false (blank n))) p') :
    Fits sem (Cfg.one (T.lkIns a (blank n, .free emp)) 0 test p' none) emp := by
  obtain ⟨z, hz⟩ := fit
  have act := TAct.newlock (sem := sem) a (blank n) emp (thr_precise _) fresh rfl
    (join_comm (join_emp p)) j
  obtain ⟨y, hy⟩ := act.fitsAt_thr (σ := Cfg.one T 0 test p none) trivial hz (FMap.val_single_self ..) test
  unfold Cfg.one at hy
  rw [one_setThr] at hy
  exact ⟨y, hy⟩

/-- Even at equal levels there is a completed run with the original table
and part. The four operations nevertheless admit no threadwise total triple. -/
private theorem standardX4 (lo hi : ℕ) (bad : lo ≤ hi) :
    ∃ (D : Finset ℕ) (T : Tab) (p : PartN), Start still D T 0 p none .unit ∧
      Fits sem (Cfg.one T 0 test p none) emp ∧ EquivRet M sem D test ret p ∧
      Ends M sem still D (Cfg.one T 0 test p none) .unit
        (((Cfg.one T 0 ret p none).dropThr 0).putOut 0 .unit p) .unit ∧
      (∀ Sp m O, M.SafeDTotRev True sem (thr ℕ).lvl (fun _ _ => Set.univ) Sp D ret p m O) ∧
      ∀ Q Sp D' m O, ¬ M.SafeDTotRev True sem (thr ℕ).lvl Q Sp D' test p m O := by
  let T : Tab := (Tbl.nil.lkIns 1 (blank lo, .free emp)).lkIns 2 (blank hi, .free emp)
  let p₁ := cell (Heap ℕ) 1 (LCell.full false (blank lo))
  let p : PartN := (p₁.1, p₁.2.1, p₁.2.2.1.insert 2 (LCell.full false (blank hi)), p₁.2.2.2)
  let D : Finset ℕ := insert 0 (insert 1 (insert 2 (supp p)))
  have j : Join p₁ (cell (Heap ℕ) 2 (LCell.full false (blank hi))) p :=
    join_cell_of_not_mem _ (by change 2 ∉ ({1} : Finset ℕ); decide)
  have fit₀ : Fits sem (Cfg.one Tbl.nil 0 test emp none) emp := ⟨_, fitsAt_one (join_emp emp)⟩
  have fit₁ := extend (a := 1) (n := lo) fit₀ rfl (join_comm (join_emp p₁))
  have fit := extend fit₁ (FMap.val_insert_of_ne _ (by decide : 2 ≠ 1) _) j
  have entry (k : ℕ) : Supports (↑D : Set ℕ) (blank k, LockE.free (emp : PartN)) :=
    supports_pair (fun _ _ => rfl) (LockE.supports_free (by simp [supp_emp]))
  have tbl : Supports (↑D : Set ℕ) T :=
    Tbl.supports_lkIns (Tbl.supports_lkIns Tbl.supports_nil (by simp [D]) (entry lo))
      (by simp [D]) (entry hi)
  have known : Start still D T 0 p none .unit :=
    ⟨Env.still_named (by simp [supp_emp]), by simp [D], tbl, by intro a h; simp [D, h],
      (fun _ e => by cases e), fun _ _ => rfl⟩
  have h₁ : p.2.2.1.val 1 = some (LCell.full false (blank lo)) :=
    (FMap.val_insert_of_ne _ (by decide : 1 ≠ 2) _).trans (FMap.val_single_self ..)
  have h₂ : p.2.2.1.val 2 = some (LCell.full false (blank hi)) := FMap.val_insert_self ..
  obtain ⟨eq, total, no⟩ := SC.Pool.equivR_not_safeDTot (M := M) (lvl := (thr ℕ).lvl)
    (x := PUnit.unit) (Sp := fun _ => ∅) (D := D)
    Heap.w1 (Designated.Ref.Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr ℕ).sem_smul h₁ h₂ (by decide)
    rfl (fun _ h => h) rfl (fun _ h => h) (by simp [D]) (by simp [D])
    (fun π _ => Tree.smul_ret π _) bad
  exact ⟨D, T, p, known, fit, eq,
    LeRet.exists_end eq.1 (fun _ _ _ _ _ _ h => h) (Finset.Subset.refl D) known fit,
    total, no⟩

end

end SSA.LevelsClient
