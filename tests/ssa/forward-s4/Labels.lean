module

import Silmaril.SSA.KrishnaswamiForwardS4.Thms
import all tests.ssa.«lazy-back-start».Examples

/-! A standard-heap instance of Neel Krishnaswami's explanation of the label
change in ssa-v2, notes/concurrent/refinement.md §4.15 at b4b5a438, line 5704.
Independent Silmaril proof. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V85664de6.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn TakesPool)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)
open _root_.SSA.V79f482db.SC.Pool (IsTake)
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev freeState : LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) E.Q := { old with free := {3} }
abbrev beginRest := SSA.V710257e1.SC.Pool.LzSt.start S (Val ℕ) (emp : R) freeState D
abbrev next (_ : Val ℕ) : Tree (thrSigF ℕ (Std.Fml ℕ) S).R (Val ℕ) := .ret (.num 7)
abbrev observer := Env.goOn M sem E (fun _ => False) next
abbrev before : observer.Q := (old.pool, emp, freeState)
abbrev resumed := (old.pool.setThr 0 (next (.num 7)) emp).putTok 0 none
abbrev after : observer.Q := (resumed, emp, freeState)
abbrev label (v : Val ℕ) : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) (Val ℕ) := .cont 0 v emp none
abbrev reported := old.pool.putOut 0 (.num 7) emp

private theorem resume (v : Val ℕ) :
    RsThr M sem liberal next before ∅ ∅ (label v) after := by
  refine RsThr.resume (by simp [old, LibSt.start]) (by simp [old, LibSt.start]) ?_
  change BigJoin (resumed.part (SSA.SC.Pool.stripTok ∅ (emp : R))) resumed.slots emp
  rw [stripTok_empty]
  refine SSA.V35c1ddb8.BigJoin.of_all_emp ?_
  intro j h
  simp [Cfg.slots, resumed, Cfg.setThr, Cfg.putTok, old, LibSt.start, Tbl.nil] at h
  rcases h with rfl | rfl | rfl <;> simp [Cfg.part, resumed, Cfg.setThr, Cfg.putTok, old, LibSt.start]

private theorem good : Disjoint (label (.num 7)).given freeState.free := by
  change Disjoint ({0} ∪ (supp (.num 7 : Val ℕ) ∪ (supp (emp : R) ∪ supp (none : Option (Std.Fml ℕ)))))
    ({3} : Finset ℕ)
  simp [Val.supp_num, supp_none, NomSepAlg.supp_emp]

private theorem bad : ¬ Disjoint (label (.name 3)).given freeState.free := by
  change ¬ Disjoint ({0} ∪ (supp (.name 3 : Val ℕ) ∪ (supp (emp : R) ∪ supp (none : Option (Std.Fml ℕ)))))
    ({3} : Finset ℕ)
  simp [Val.supp_name]

/-- Both observer labels resume the same constant continuation. Only the
numeric one agrees with the value this pool actually put in its outbox. -/
theorem twoLabels :
    RsThr M sem liberal next before ∅ ∅ (label (.num 7)) after ∧
    RsThr M sem liberal next before ∅ ∅ (label (.name 3)) after ∧
    Disjoint (label (.num 7)).given freeState.free ∧
    ¬ Disjoint (label (.name 3)).given freeState.free ∧
    TakesOut [] beginRest (label (.name 3)) ∧
    TakesPool ∅ ∅ (label (.num 7)) ∧ ¬ IsTake (label (.num 7)) :=
  ⟨resume _, resume _, good, bad, trivial, trivial, id⟩

abbrev cleared := (reported.dropOut 0).dropTok 0

private theorem fit : FitsAt sem reported emp emp ∧ FitsAt sem cleared emp emp := by
  have base : FitsAt sem source emp emp := fitsAt_one (join_emp emp)
  constructor
  · refine ⟨SSA.V35c1ddb8.BigJoin.of_all_emp ?_, base.agree, base.good, Finset.disjoint_empty_left _⟩
    intro j h
    simp [Cfg.slots, reported, Cfg.putOut, old, LibSt.start, Tbl.nil] at h
    rcases h with rfl | rfl | rfl <;> simp [Cfg.part, reported, Cfg.putOut, old, LibSt.start]
  · refine ⟨SSA.V35c1ddb8.BigJoin.of_all_emp ?_, base.agree, base.good, Finset.disjoint_empty_left _⟩
    intro j h
    simp [Cfg.slots, cleared, reported, Cfg.dropTok, Cfg.dropOut, Cfg.putOut, old, LibSt.start, Tbl.nil] at h
    rcases h with rfl | rfl <;> rfl

/-- The numeric continuation gives a fitting, unmarked system move.
The other observer label cannot collect from this same round pool. -/
theorem actualCollection :
    (sys M sem observer).move (D, reported, before) false
      (D ∪ ∅ ∪ supp (𝔸 := ℕ) (emp : R).1, cleared, after) ∧
    ¬ Move sem reported emp (label (.name 3)) cleared emp := by
  constructor
  · have mv : observer.move before ∅ ∅ (label (.num 7)) false after :=
      Or.inl ⟨resume _, by simp⟩
    have collect : Move sem reported emp (label (.num 7)) cleared emp :=
      Move.cont (by simp [reported, Cfg.putOut]) (join_emp emp) (join_emp emp)
    exact EMove.mk fit.1 mv collect ⟨emp, fit.2⟩ (Finset.disjoint_empty_left _)
  · intro h
    cases h with
    | cont val _ _ => simp [reported, Cfg.putOut] at val

/-- With both maps the identity, the new disclosure premise for the
numeric label holds. The old premise for all labels between the same
observer states fails. This only separates the premises. -/
theorem selectedLabel :
    (∀ lz, LRel (fun (z z' : Val ℕ) => z' = z) (label (.num 7)) lz →
      Disjoint lz.given freeState.free) ∧
    ¬ (∀ B N lb lz, RsThr M sem liberal next before B N lb after →
      TakesOut [] beginRest lb → LRel (fun (z z' : Val ℕ) => z' = z) lb lz →
      Disjoint lz.given freeState.free) := by
  constructor
  · intro lz h
    cases h with
    | cont _ _ _ eq => cases eq; exact good
  · intro h
    exact bad (h ∅ ∅ _ _ (resume (.name 3)) trivial (.cont 0 emp none rfl))

end
end SSA.V85664de6.SC.Pool.Examples
