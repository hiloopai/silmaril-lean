module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Launch
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Recovery
import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Thms

/-! Both simultaneous lifetimes are reachable. The waiting parent has
no memory node and both children are enabled. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs

open _root_.SSA.Nom
open _root_.SSA.RAV (supp_wr_subset)
open _root_.SSA (FMap)

private theorem fresh₀ (i : Nat) : Fresh blank i :=
  fresh_initial.2 ⟨by simp [SSA.RA.View.supp_zero], by simp [FMap.supp_empty]⟩

private theorem fresh_more {i a : Nat} {V : View} {g : History} (h : Fresh (initial V g) i)
    (n : i ≠ a) : Fresh ((initial V g).stamp 0 a 0 clock) i := by
  obtain ⟨hv, hg⟩ := fresh_initial.1 h
  apply fresh_initial.2
  constructor
  · intro hx
    simpa [n, hv] using SSA.RA.View.supp_set_subset V a clock hx
  · intro hx
    have e := supp_wr_subset g a clock clock.property (value 0) V hx
    dsimp only [value] at e
    simp [Val.supp_num, n, hg, hv] at e

private theorem fresh_spawn {i j : Nat} {V : View} {g : History} (h : Fresh (initial V g) i)
    (n : i ≠ j) : Fresh ((initial V g).spawn 0 j) i := by
  obtain ⟨hv, hg⟩ := fresh_initial.1 h
  refine ⟨?_, hg⟩
  change i ∉ supp (𝔸 := Nat) (V, FMap.empty.insert j V, (FMap.empty : FMap Nat View))
  rw [supp_prod, supp_prod, FMap.supp_empty]
  simp only [Finset.union_empty, Finset.mem_union, hv, false_or]
  intro hx
  simpa [n, hv, FMap.supp_empty] using FMap.supp_insert_subset FMap.empty j V hx

theorem setup : Execution Reply blank prelude loaded := by
  have a := (alloc_iff (c := first) (t := 0) (b := 0) (fresh₀ 8)).2 ⟨clock, rfl⟩
  have b :=
    (alloc_iff (c := second) (t := 0) (b := 0) (fresh_more (a := 8) (fresh₀ 9) (by decide))).2 ⟨clock, rfl⟩
  have in1 : Fresh cells 20 := fresh_more (fresh_more (fresh₀ 20) (by decide)) (by decide)
  have in2 : Fresh (cells.spawn 0 20) 21 :=
    fresh_spawn (fresh_more (fresh_more (fresh₀ 21) (by decide)) (by decide)) (by decide)
  exact .cons a (.cons b (.cons ⟨in1.1, in1.2, rfl⟩ (.cons ⟨in2.1, in2.2, rfl⟩ (.nil _))))

theorem current₁ : ∃ g, Holds g loaded 20 8 0 := by
  let V := (SSA.RA.View.zero : View).set 8 1
  let g := wr FMap.empty 9 1 (by decide) (value 0) V
  refine ⟨g, by change 8 ∉ ({9} : Finset Nat); decide, clock, .zero, ?_, ?_⟩
  · exact insert_exchange FMap.empty (show 8 ≠ 9 by decide) _ _
  · change V ≤ V.set 9 1
    apply SSA.RA.View.le_set
    decide

theorem current₂ : Holds aOnly.mem loaded 21 9 0 := by
  refine ⟨?_, clock, aOnly.view 0, rfl, ?_⟩
  · change 9 ∉ ({8} : Finset Nat)
    decide
  · change (aOnly.view 0).set 9 1 ≤ (aOnly.view 0).set 9 1
    exact le_rfl

theorem enter : ∃ m,
    Coupled LegacyCode.source emptyHeap (SSA.RAGhostFree.target DesignatedCode.program) blank prelude
      LegacyCode.opened (fromSail m).2 DesignatedCode.running loaded ∧ Ready pair tasks (fromSail m) fromRAV := by
  rw [Proofs.LegacyCode.real]
  have agree : agrees emptyHeap.bytes (SSA.RAV.erase blank.mem) := initial_agreement
  obtain ⟨m, path⟩ := couple agree Proofs.LegacyCode.reached.1 ⟨Proofs.DesignatedCode.reached.1, setup⟩
  refine ⟨m, path, ⟨⟨m, rfl⟩, path.forget.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    change LegacyCode.l₂.admits (.free (pair.id i) (pair.cell i))
    cases i <;> constructor <;> decide
  · intro i
    cases i
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
  · intro i; cases i <;> rfl
  · intro i
    cases i
    · obtain ⟨_, seen⟩ := current₁
      exact ⟨_, _, seen⟩
    · exact ⟨_, _, current₂⟩
  · intro i; cases i
    · exact ⟨doneChild, Proofs.LegacyCode.reached.2.1⟩
    · exact ⟨doneChild, Proofs.LegacyCode.reached.2.2.1⟩
  · intro i; cases i
    · exact ⟨doneChild, Proofs.DesignatedCode.reached.2.1⟩
    · exact ⟨doneChild, Proofs.DesignatedCode.reached.2.2.1⟩

private theorem quiet_end : Quiet (doneChild : T Sig) := by
  intro _ _ _ eq
  cases SSA.Tree.node_kind_eq eq

theorem closed : Closed pair tasks fromRAV := by
  intro j t h
  change DesignatedCode.running.tree j = some t at h
  obtain ⟨_, a, b, main⟩ := Proofs.DesignatedCode.reached
  cases j with
  | inr k =>
    cases k
    obtain rfl := Option.some.inj (h.symm.trans main)
    left
    intro _ _ _ eq
    cases SSA.Tree.node_kind_eq eq
  | inl k =>
    have id : k = 20 ∨ k = 21 := by
      have here := St.mem_threads.2 ⟨_, h⟩
      unfold DesignatedCode.running two one at here
      rw [St.threads_addThr, St.threads_setTree, St.threads_addThr] at here
      dsimp only [St.threads, St.init] at here
      simp at here
      omega
    right
    cases id with
    | inl e => subst k; exact ⟨false, doneChild, rfl, Option.some.inj (h.symm.trans a), quiet_end⟩
    | inr e => subst k; exact ⟨true, doneChild, rfl, Option.some.inj (h.symm.trans b), quiet_end⟩

/-- Both children are enabled, and the parent has to wait on its first join. -/
theorem overlap :
    DesignatedCode.running.Enabled (.inl 20) ∧ DesignatedCode.running.Enabled (.inl 21) ∧
      DesignatedCode.running.JoinWait 20 := by
  obtain ⟨_, a, b, _⟩ := Proofs.DesignatedCode.reached
  have mode : DesignatedCode.running.mode 20 = some .joinable := by
    unfold DesignatedCode.running two one
    rw [St.mode_addThr_of_ne (by decide), St.mode_setTree, St.mode_addThr_self]
  exact ⟨⟨_, a, St.enabledT_base ..⟩, ⟨_, b, St.enabledT_base ..⟩,
    St.joinWait_iff.2 ⟨mode, _, a, SSA.not_ended_base (S := Sig) .write _ _⟩⟩

theorem ends (m : Mem) : Ends pair tasks (fromSail m) := by
  intro i
  refine ⟨doneChild, ?_, fun _ _ e => ?_⟩
  · cases i
    · exact Proofs.LegacyCode.reached.2.1
    · exact Proofs.LegacyCode.reached.2.2.1
  · cases SSA.Tree.node_kind_eq e

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs
