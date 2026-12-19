module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Terms

/-! Check finite support, room for both live allocations and fresh names
at the two successive forks. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

open _root_.SSA.Nom

section
variable {S : SSA.ActSig} [∀ k, Nominal Nat (S.Arg k)] [∀ k, Nominal Nat (S.Ret k)]
variable {x y r : T S} {D : Finset Nat}

theorem bound (h : Supports (↑D : Set Nat) r) : supp (St.init r : St Nat S (Val Nat)) ⊆ D := by
  have here := St.tree_init_main ⟨_, h⟩
  refine supp_subset (St.supports_of ?_ ?_ (Finset.empty_subset _) (Finset.empty_subset _))
  · rw [St.tree_main] at here
    rw [Option.some.inj here]; exact h
  · intro _ _ e; cases e

theorem launched (h : Supports (↑({8, 9} : Finset Nat) : Set Nat) (fork2 x y r)) :
    (one x y r).tree Thr.main = some (forkAt y (fun j => joins 20 j r)) ∧
    21 ∉ supp (one x y r) ∧ (two x y r).tree (.inl 20) = some x ∧
    (two x y r).tree (.inl 21) = some y ∧ (two x y r).tree Thr.main = some (joins 20 21 r) := by
  let D : Finset Nat := {8, 9, 20}
  have inc : {8, 9} ⊆ D := by decide
  have a : Supports (↑D : Set Nat) (forkAt y (fun j => joins 20 j r)) :=
    SSA.Tree.supports_sub_of_supports (r := Sum.inl 20) h inc
      (fun π hp => congrArg Sum.inl (hp 20 (by decide)))
  have b : Supports (↑D : Set Nat) x :=
    SSA.Tree.supports_sub_of_supports (r := Sum.inr .unit) h inc (fun _ _ => rfl)
  have in1 : (one x y r).tree Thr.main = _ :=
    (St.tree_addThr_of_ne (show Thr.main ≠ .inl 20 by decide) x).trans (St.tree_init_main ⟨_, a⟩)
  have in2 : (one x y r).tree (.inl 20) = some x := St.tree_addThr_self _ _ ⟨_, b⟩
  have dom : (one x y r).thr.dom = {20} := by unfold one; rw [St.thr_dom_addThr]; rfl
  have sup : supp (one x y r) ⊆ D := by
    apply supp_subset
    refine St.supports_of ?_ ?_ (by rw [dom]; decide) (by exact Finset.empty_subset _)
    · rw [St.tree_main] at in1; rw [Option.some.inj in1]; exact a
    · intro j v hh
      have mem : j ∈ (one x y r).thr.dom := ((one x y r).thr.hdom _).2 (hh.trans_ne (Option.some_ne_none _))
      rw [dom] at mem
      obtain rfl := Finset.mem_singleton.mp mem
      rw [St.tree_inl, hh] at in2
      have ev : v.1.val = x := Option.some.inj in2
      rw [ev]; exact b
  refine ⟨in1, fun hx => (show 21 ∉ D by decide) (sup hx), ?_, ?_, ?_⟩
  · unfold two
    rw [St.tree_addThr_of_ne (by decide), St.tree_setTree_of_ne (by decide)]
    exact in2
  · exact St.tree_addThr_self _ _ ⟨_, SSA.Tree.supports_node_sub a (.inr .unit)⟩
  · unfold two
    rw [St.tree_addThr_of_ne (by decide)]
    exact St.tree_setTree_self (St.mem_threads.2 ⟨_, in1⟩) ⟨_, SSA.Tree.supports_node_sub a (.inl 21)⟩

end

namespace DesignatedCode
open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.DesignatedCode

theorem reached :
    Execution Request (SSA.RAGhostFree.target DesignatedCode.program) prelude running ∧
    running.tree (.inl 20) = some worker₁ ∧ running.tree (.inl 21) = some worker₂ ∧
    running.tree Thr.main = some (joins 20 21 (ret 8 9)) := by
  have h := SSA.Designated.ETm.supports_den₀ (T := SSA.Designated.SC.Std.thr Nat)
    DesignatedCode.program.erased PUnit.unit
  erw [SSA.supp_unit] at h
  have n := (St.tree_init_main ⟨_, h⟩).trans (congrArg some start)
  let p := St.init (alloc (body 8))
  let q := St.init (body 8 9)
  let u := one worker₁ worker₂ (ret 8 9)
  have al : Request (SSA.RAGhostFree.target DesignatedCode.program) (.alloc 0 first 0) p :=
    .alloc (t := 0) (b := 0) n (fun hx => Finset.notMem_empty _ (bound h hx))
  rw [start] at h
  have ha : Supports (↑({8} : Finset Nat) : Set Nat) (alloc (body 8)) :=
    SSA.Tree.supports_sub_of_supports (r := (8 : Nat)) h (Finset.empty_subset _) (fun _ hp => hp 8 (by decide))
  have hb : Supports (↑({8, 9} : Finset Nat) : Set Nat) (body 8 9) :=
    SSA.Tree.supports_sub_of_supports (r := (9 : Nat)) ha (by decide) (fun _ hp => hp 9 (by decide))
  have bl : Request p (.alloc 0 second 0) q :=
    .alloc (t := 0) (b := 0) (St.tree_init_main ⟨_, ha⟩)
      (fun hx => (show 9 ∉ ({8} : Finset Nat) by decide) (bound ha hx))
  have a : Request q (.sync 0 (.spawn 20)) u :=
    .fork (t := 0) (St.tree_init_main ⟨_, hb⟩) (by decide)
      (fun hx => (show 20 ∉ ({8, 9} : Finset Nat) by decide) (bound hb hx))
  obtain ⟨node, out, tr⟩ := launched hb
  have b : Request u (.sync 0 (.spawn 21)) running := .fork (t := 0) node (by decide) out
  exact ⟨.cons al (.cons bl (.cons a (.cons b (.nil _)))), tr⟩
end DesignatedCode

namespace LegacyCode
open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.LegacyCode
open MixedScheduler (parent)
open RaceUB.Protocol (World)

theorem real : source = entry := by
  dsimp only [source, entry, MixedScheduler.site, SSA.RAModelBridge.start,
    SSA.RAModelBridge.startAt, SSA.RAModelBridge.Memory.initial]
  rw [start]
  rw [show supp (𝔸 := Nat) (SSA.RAV.erase (SSA.FMap.empty : History)) = ∅ by
    simpa [SSA.FMap.supp_empty] using SSA.RAV.supp_erase_subset (SSA.FMap.empty : History)]
  rfl

theorem reached : Execution (Offer 0) entry prelude opened ∧
    running.tree (.inl 20) = some worker₁ ∧ running.tree (.inl 21) = some worker₂ ∧
    running.tree Thr.main = some (joins 20 21 (ret 8 9)) := by
  have h := SSA.Tree.forget_supports (SSA.Ref.CTm.supports_den LegacyCode.program PUnit.unit)
  erw [SSA.Std.supp_punit] at h
  rw [start] at h
  have n := St.tree_init_main ⟨_, h⟩
  let D := entry.site.known
  have known : D = {0} := rfl
  let p : Cut (Val Nat) := ⟨⟨St.init (alloc (body 8)), D ∪ {8}⟩, parent, l₁⟩
  let q : Cut (Val Nat) := ⟨⟨St.init (body 8 9), D ∪ {8} ∪ {9}⟩, parent, l₂⟩
  let u : Cut (Val Nat) :=
    ⟨⟨one worker₁ worker₂ (ret 8 9), D ∪ {8} ∪ {9} ∪ {20}⟩, activate parent 20, l₂⟩
  have al : Offer 0 entry (.alloc 0 first 0) p :=
    ⟨.alloc (q := entry.site) (κ := fun a => alloc (body a)) (i := Thr.main) (b := 0) n
      (by change 8 ∉ D; simp [known])
      (fun hx => Finset.notMem_empty _ (bound h hx)),
      ⟨rfl, ⟨8, rfl⟩, rfl⟩, ⟨by change 8 ∉ (∅ : Finset Nat); simp, rfl,
        by change ({} : Alloc.Table).room ⟨8, 1⟩ 1; decide⟩, rfl⟩
  have ha : Supports (↑({8} : Finset Nat) : Set Nat) (alloc (body 8)) :=
    SSA.Tree.supports_sub_of_supports (r := (8 : Nat)) h (Finset.empty_subset _) (fun _ hp => hp 8 (by decide))
  have hb : Supports (↑({8, 9} : Finset Nat) : Set Nat) (body 8 9) :=
    SSA.Tree.supports_sub_of_supports (r := (9 : Nat)) ha (by decide) (fun _ hp => hp 9 (by decide))
  have bl : Offer 0 p (.alloc 0 second 0) q :=
    ⟨.alloc (q := p.site) (κ := body 8) (i := Thr.main) (b := 0) (St.tree_init_main ⟨_, ha⟩)
      (by change 9 ∉ D ∪ {8}; simp [known])
      (fun hx => (show 9 ∉ ({8} : Finset Nat) by decide) (bound ha hx)),
      ⟨rfl, ⟨9, rfl⟩, rfl⟩, ⟨by change 9 ∉ (∅ : Finset Nat); simp, rfl,
        by change (⟨[first.block], 1⟩ : Alloc.Table).room ⟨9, 1⟩ 1; decide⟩, rfl⟩
  have a : Offer 0 q (.sync 0 (.spawn 20)) u :=
    ⟨.sync (.fork (q := q.site) (i := Thr.main) (St.tree_init_main ⟨_, hb⟩)
      (fun hx => (show 20 ∉ ({8, 9} : Finset Nat) by decide) (bound hb hx)) (by simp [q, known])),
      rfl, trivial, rfl⟩
  obtain ⟨node, out, tr⟩ := launched hb
  have b : Offer 0 u (.sync 0 (.spawn 21)) opened :=
    ⟨.sync (.fork (q := u.site) (i := Thr.main) node out (by simp [u, known])), rfl, trivial, rfl⟩
  exact ⟨.cons al (.cons bl (.cons a (.cons b (.nil _)))), tr⟩
end LegacyCode

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs
