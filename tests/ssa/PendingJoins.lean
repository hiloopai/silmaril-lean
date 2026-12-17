module

import Silmaril.SSA.PendingJoins.Thms
import Silmaril.SSA.RestrictiveExits.Partial.Thms
import Silmaril.SSA.RestrictiveExits.Trees.Thms

/-! Full outer equations on Neel Krishnaswami's original standard heap. -/

open SSA SSA.Std SSA.Ref Silmaril.SSA.RestrictiveExits
open Silmaril.SSA.PendingJoins Uniform Partial
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev U : CAssn T [] := .emp
private abbrev r := Scheduler.one.emb T
private abbrev s := Scheduler.two.emb T
private theorem live : FromEmpty r := (Scheduler.both U).1
private theorem padded : FromEmpty s := (Scheduler.both U).2

-- The pair really meets the S8 premises. Tree equality and inner separation
-- are prior results. Neither supplies an unrestricted outer derivation.
private theorem boundary : LEqv Scheduler.one Scheduler.two ∧
    r.den () = s.den () ∧ ¬ D (.eqReg false .top r s U) :=
  ⟨Scheduler.dead_entry, Trees.den_eq T Scheduler.dead_entry (),
    Cycles.separate ⟨stPart T SepAlg.emp, rfl⟩⟩

private theorem exchange (P : CAssn T []) :
    EqualAt P (parallel r s) (parallel s r) ∧ EqualAt P (joined r s) r :=
  ⟨parallel_comm live padded, joined_eq live (padded.frame P)⟩

private theorem reassociate (P : CAssn T []) :
    EqualAt P (parallel (parallel r s) r) (parallel r (parallel s r)) :=
  parallel_assoc live padded live

private theorem mustSeeJoin {A : Type} (f : NoExit ℕ [] → A)
    (sound : ∀ x y, EqualAt U x y → f x = f y) (h : f r ≠ f s) :
    f (joined r s) ≠ f (parallel r s) ∨ f (joined s r) ≠ f (parallel s r) :=
  detects_join live padded f sound h

-- An equation between the two guarded executions is precisely the
-- outstanding suspended-label equation at the original precondition.
private theorem guardedLabel (P : CAssn T []) (φ : Fx) :
    EqualAt P (Cell.withCell .parent r) (Cell.withCell .child s) ↔
      D (.eqLab true .top ((suspend Scheduler.one).emb T) ((suspend Scheduler.two).emb T)
        (.arr .unit P.wk φ)) :=
  (Cell.cancel_iff _ _ (Scheduler.both P).1 (Scheduler.both P).2).trans
    (suspend_iff (Scheduler.both P).1 (Scheduler.both P).2).symm

-- The two cells have different addresses. The frame contains a pointer
-- to the protocol's address, even after the first free.
private abbrev Γ : Ctx sig := [Cell.loc, Cell.loc]
private abbrev x : Cell.Arg Γ := .var .z
private abbrev y : Cell.Arg Γ := .var (.s .z)
private abbrev γ : (model ℕ).env Γ := (((), (1 : ℕ)), (0 : ℕ))
private abbrev F : CAssn T Γ := Cell.owns y
private abbrev frame : Heap ℕ := Heap.single 1 (.name 0)
private abbrev full : Heap ℕ := frame.set 0 (.num 9)

private theorem addr : (model ℕ).val x γ = (0 : ℕ) := val_var_z γ

private theorem other : (model ℕ).val y γ = (1 : ℕ) :=
  (val_var_s .z γ).trans (val_var_z γ.1)

private theorem admitted : stPart T full ∈ ((Cell.owns x).star F).sat γ := by
  have j := Heap.join_single (h := frame) (l := 0) (by simp [frame]) (.num 9)
  unfold F Cell.owns
  rw [← liftA_star]
  refine ⟨⟨_, _, ?_, ?_, SepAlg.join_comm j⟩, rfl, rfl⟩
  · rw [mem_ptAny, addr]; exact ⟨_, rfl⟩
  · rw [mem_ptAny, other]; exact ⟨.name 0, rfl⟩

private theorem release :
    (model ℕ).Mt.Step (Tree.op (freeA (0 : ℕ))) full ∅ (Tree.ret PUnit.unit) frame :=
  step_free_iff.mpr ⟨by simp [full], rfl, (Heap.erase_set (by simp [frame]) _).symm⟩

private theorem unblocks :
    (model ℕ).Mt.step (inhaleA .unit (((ptAny x).wk (A := .unit)).fam γ)) full = some ∅ ∧
    ∃ O, (model ℕ).Mt.step (inhaleA .unit (((ptAny x).wk (A := .unit)).fam γ)) frame = some O ∧
      O.Nonempty := by
  constructor
  · rw [Cell.blocked_iff, addr]
    simp [full]
  · have h := (Cell.blocked_iff x γ frame).not.mpr (by rw [addr]; simp [frame])
    rw [Machine.withGhostT_step_inhale] at h ⊢
    exact ⟨_, rfl, Set.nonempty_iff_ne_empty.mpr (fun e => h (congrArg some e))⟩

private theorem sameExit :
    D (.eqReg true (Cell.done F) (Cell.handoff .parent x) (Cell.handoff .child x) ((Cell.owns x).star F)) :=
  .transReg (Cell.handoff_eq .parent x F) (.symmReg (Cell.handoff_eq .child x F))

-- A continuation with an ordinary unit exit and a nonempty promised resource.
private theorem returning (a b : Cell.Frees) :
    D (.reg .part (Cell.done F) (Cell.withCell a (Cell.handoff b x)) ((Cell.owns x).star F) Fx.none) ∧
    D (.eqReg true (Cell.done F) (Cell.withCell a (Cell.handoff b x)) (Cell.clear x) ((Cell.owns x).star F)) := by
  have h := Cell.handoff_type b x F
  exact ⟨Cell.withCell_type a h, .transReg (Cell.cancel a h) (Cell.handoff_eq b x F)⟩

#print axioms Silmaril.SSA.PendingJoins.parallel_comm
#print axioms Silmaril.SSA.PendingJoins.parallel_assoc
#print axioms Silmaril.SSA.PendingJoins.detects_join
#print axioms Silmaril.SSA.PendingJoins.invisible_join
#print axioms Silmaril.SSA.PendingJoins.Cell.handoff_eq
#print axioms Silmaril.SSA.PendingJoins.Cell.blocked_iff
#print axioms Silmaril.SSA.PendingJoins.Cell.cancel_iff
#print axioms guardedLabel
#print axioms admitted
#print axioms unblocks
#print axioms returning
