module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Validity

/-!
# Choice with no change to the initial reservation

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

variable {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit} {D : Finset ℕ} {σ : Config} {q : E.Q}
  {t : ℕ} {T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml} {o : Option (thr ℕ).Fml}
  {p z : Owned} {l r : (thr ℕ).Tr Unit}

theorem flip_step {g : Owned} (f : FitsAt (thr ℕ).sem σ g z) (ht : σ.pool.val t = some (flip l r, p))
    (b : Bool) : Step (model ℕ).Mt (thr ℕ).sem σ g t ∅ (supp z.1) (σ.setThr t (if b then l else r) p) := by
  let s := (model ℕ).flipS
  let v := if b then s.l else s.r
  obtain ⟨g, parts, j⟩ := f.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at j
  have st : (model ℕ).Mt.ActStep s.ch z.1 ∅ v z.1 := by
    refine ⟨_, s.step_eq _, ?_, Finset.empty_subset _, by simp⟩
    cases b
    · exact .inr rfl
    · exact .inl rfl
  have step := Step.base (sem := (thr ℕ).sem) ht parts j st j.1
  have e : Sum.elim (fun _ => l) (fun _ => r) v = if b then l else r := by cases b <;> rfl
  have sub : supp (𝔸 := ℕ) (v, z.1) ⊆ supp z.1 := supp_subset fun π fix => by
    refine Prod.ext ?_ (supp_supports _ π fix)
    cases b <;> rfl
  erw [e, Finset.union_eq_left.mpr sub] at step
  exact step

theorem turn (f : FitsAt (thr ℕ).sem σ (E.part q) z) (ht : σ.pool.val t = some (flip l r, p)) (b : Bool) :
    (sys (model ℕ).Mt (thr ℕ).sem E).step (D, σ, q)
      (D ∪ supp z.1, σ.setThr t (if b then l else r) p, q) := by
  have step := flip_step f ht b
  have a := EStep.mk (D := D) (q := q) (part := E.part) f step (by simp)
  rw [Finset.union_assoc, Finset.union_self] at a
  exact a

theorem branch {u x y : Stage} (eq : run u = flip (run x) (run y))
    (f : FitsAt (thr ℕ).sem (Cfg.one T t (run u) p o) (E.part q) z) (b : Bool) :
    (sys (model ℕ).Mt (thr ℕ).sem E).step (D, Cfg.one T t (run u) p o, q)
      (D ∪ supp z.1, Cfg.one T t (run (if b then x else y)) p o, q) := by
  have h : (Cfg.one T t (run u) p o).pool.val t = some (flip (run x) (run y), p) := by
    rw [← eq]
    exact FMap.val_single_self _ _
  have go := turn (D := D) f h b
  have e : (Cfg.one T t (run u) p o).setThr t (if b then run x else run y) p =
      Cfg.one T t (run (if b then x else y)) p o := by cases b <;> exact one_setThr T ..
  rw [e] at go
  exact go

theorem advance [MulAction (FinPerm ℕ) E.Q] (sub : names ⊆ D) (start : Start E D T t p o q)
    (fit : Fits (thr ℕ).sem (Cfg.one T t (run (.count 0)) p o) (E.part q))
    {u x y : Stage} (eq : run u = flip (run x) (run y)) (b : Bool) :
    (sys (model ℕ).Mt (thr ℕ).sem E).step (D, Cfg.one T t (run u) p o, q)
      (D, Cfg.one T t (run (if b then x else y)) p o, q) := by
  obtain ⟨_, f⟩ := (fits_one_iff (c' := run u)).mp fit
  have known := start.known ((validity u).sup.mono (Finset.coe_subset.mpr sub))
  have go := branch (D := D) eq f b
  rwa [Finset.union_eq_left.mpr (known.supp_whole f)] at go

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
