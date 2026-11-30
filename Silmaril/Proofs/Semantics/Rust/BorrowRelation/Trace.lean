module

public import Silmaril.Semantics.Rust.BorrowRelation.Defs
-- Replay the Tree Borrows definitions in the proof; the theorem interface uses public APIs.
import all Silmaril.Semantics.Rust.TreeBorrows.Defs

namespace Silmaril.Proofs.Semantics.Rust.BorrowRelation

open Silmaril.Semantics.Rust
open Silmaril.Semantics.Rust.BorrowRelation
open TreeBorrows (Permission Tag)

/-- Every stored permission belongs to an ancestor of the current tag (possibly itself)
and is still live (`.reserved` or `.unique`). -/
private def OnChain (tag : Tag) (permissions : List (Tag × Permission)) : Prop :=
  ∀ entry ∈ permissions, entry.1 <+: tag ∧ (entry.2 = .reserved ∨ entry.2 = .unique)

private theorem access_chain (tag : Tag) (access : TreeBorrows.Access)
    (permissions : List (Tag × Permission)) (chain : OnChain tag permissions) :
    permissions.mapM (m := Except TreeBorrows.Fault) (fun entry =>
      match TreeBorrows.transition (TreeBorrows.accessRelation entry.1 tag) access entry.2 with
      | some next => pure (entry.1, next)
      | none => throw (TreeBorrows.Fault.permissionDenied entry.1 entry.2)) =
    .ok (match access with
      | .read => permissions
      | .write => permissions.map fun entry => (entry.1, .unique)) := by
  induction permissions with
  | nil => cases access <;> rfl
  | cons head rest ih =>
    obtain ⟨node, permission⟩ := head
    obtain ⟨isPrefix, live⟩ := chain (node, permission) (by simp)
    have localAccess := (TreeBorrows.accessRelation_eq_local_iff node tag).mpr isPrefix
    rw [List.mapM_cons, ih (fun entry mem => chain entry (List.mem_cons_of_mem _ mem))]
    change permission = .reserved ∨ permission = .unique at live
    rcases live with rfl | rfl <;> cases access <;>
      simp [localAccess, TreeBorrows.transition] <;> rfl

private theorem onChain_extend {tag : Tag} {permissions : List (Tag × Permission)}
    (chain : OnChain tag permissions) (fresh : Nat) :
    OnChain (tag ++ [fresh]) ((tag ++ [fresh], .reserved) :: permissions) := by
  intro entry mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨⟨[], List.append_nil _⟩, Or.inl rfl⟩
  · obtain ⟨isPrefix, live⟩ := chain entry mem
    exact ⟨isPrefix.trans ⟨[fresh], rfl⟩, live⟩

private theorem onChain_write {tag : Tag} {permissions : List (Tag × Permission)}
    (chain : OnChain tag permissions) :
    OnChain tag (permissions.map fun e => (e.1, .unique)) := by
  intro entry mem
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
  exact ⟨(chain old oldMem).1, Or.inr rfl⟩

private theorem permission_head (byte : UInt8) (tag : Tag) (p : Permission)
    (rest : List (Tag × Permission)) :
    (TreeBorrows.State.mk byte ((tag, p) :: rest)).permission tag = some p := by
  simp [TreeBorrows.State.permission]

private theorem tree_run_cons {state next final : TreeBorrows.State}
    {action : TreeBorrows.Action} {actions : List TreeBorrows.Action}
    {observation : TreeBorrows.Observation} {observations : List TreeBorrows.Observation}
    (step : state.step action = .ok (next, observation))
    (run : next.run actions = .ok (final, observations)) :
    state.run (action :: actions) = .ok (final, observation :: observations) := by
  rw [TreeBorrows.State.run, step]
  change (do
    let (final, observations) ← next.run actions
    pure (final, observation :: observations)) = _
  rw [run]
  rfl

private theorem run_chain (events : List Event) (current : Nat) (tag : Tag)
    (byte : UInt8) (below : List StackedBorrows.Tag) (p : Permission)
    (rest : List (Tag × Permission))
    (numbering : ((tag, p) :: rest).length = current + 1)
    (chain : OnChain tag ((tag, p) :: rest)) :
    ∃ stackedFinal treeFinal stackedObs treeObs,
      StackedBorrows.run ⟨Int.ofNat byte.toNat, current :: below, current + 1⟩
          (stackedActions current events) = (stackedObs, .ok stackedFinal) ∧
      (TreeBorrows.State.mk byte ((tag, p) :: rest)).run
          (treeActions tag (current + 1) events) = .ok (treeFinal, treeObs) ∧
      treeObs.map projectObservation = stackedObs.map some ∧
      stackedFinal.value = Int.ofNat treeFinal.value.toNat := by
  induction events generalizing current tag byte below p rest with
  | nil => exact ⟨_, _, [], [], rfl, rfl, rfl, rfl⟩
  | cons event events ih =>
    cases event with
    | retag =>
      let fresh := tag ++ [current + 1]
      have extended := onChain_extend chain (current + 1)
      have treeStep :
          (TreeBorrows.State.mk byte ((tag, p) :: rest)).step (.retag tag .mutable) =
          .ok (⟨byte, (fresh, .reserved) :: (tag, p) :: rest⟩, .retagged fresh) := by
        simp only [TreeBorrows.State.step, TreeBorrows.State.applyAccess,
          TreeBorrows.BorrowKind.initialPermission, permission_head, numbering, fresh,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        erw [access_chain _ .read _ extended]
        rfl
      have stackStep := StackedBorrows.step_retag_of_split
        ⟨Int.ofNat byte.toNat, current :: below, current + 1⟩ current [] below rfl (by simp)
      obtain ⟨stackedFinal, treeFinal, stackedObs, treeObs, stackedRun, treeRun, obsEq, valueEq⟩ :=
        ih (current + 1) fresh byte (current :: below) .reserved ((tag, p) :: rest)
          (congrArg Nat.succ numbering) extended
      refine ⟨stackedFinal, treeFinal, .retagged (current + 1) :: stackedObs,
        .retagged fresh :: treeObs, ?_, ?_, ?_, valueEq⟩
      · rw [stackedActions, StackedBorrows.run, stackStep]
        simp only [stackedRun]
      · exact tree_run_cons treeStep treeRun
      · simp [projectObservation, fresh, List.getLast?_append, obsEq]
    | write value =>
      let rest' := rest.map fun e => (e.1, Permission.unique)
      have treeStep :
          (TreeBorrows.State.mk byte ((tag, p) :: rest)).step (.write tag value) =
          .ok (⟨value, (tag, .unique) :: rest'⟩, .written) := by
        simp only [TreeBorrows.State.step, TreeBorrows.State.applyAccess,
          permission_head, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        erw [access_chain _ .write _ chain]
        rfl
      have stackStep := StackedBorrows.step_write_of_split
        ⟨Int.ofNat byte.toNat, current :: below, current + 1⟩ current
        (Int.ofNat value.toNat) [] below rfl (by simp)
      obtain ⟨stackedFinal, treeFinal, stackedObs, treeObs, stackedRun, treeRun, obsEq, valueEq⟩ :=
        ih current tag value below .unique rest' (by simpa [rest'] using numbering)
          (onChain_write chain)
      refine ⟨stackedFinal, treeFinal, .wrote :: stackedObs, .written :: treeObs,
        ?_, ?_, ?_, valueEq⟩
      · rw [stackedActions, StackedBorrows.run, stackStep]
        simp only [stackedRun]
      · exact tree_run_cons treeStep treeRun
      · simp [projectObservation, obsEq]

public theorem nested_agreement (initial : UInt8) (events : List Event) :
    ∃ stackedFinal treeFinal stackedObs treeObs,
      StackedBorrows.run (StackedBorrows.State.initial (Int.ofNat initial.toNat))
          (stackedActions 0 events) = (stackedObs, .ok stackedFinal) ∧
      (TreeBorrows.State.initial initial).run (treeActions TreeBorrows.Tag.root 1 events) =
          .ok (treeFinal, treeObs) ∧
      treeObs.map projectObservation = stackedObs.map some ∧
      stackedFinal.value = Int.ofNat treeFinal.value.toNat := by
  exact run_chain events 0 TreeBorrows.Tag.root initial [] .unique [] rfl (by
    intro entry mem
    cases List.mem_singleton.mp mem
    exact ⟨⟨[], rfl⟩, Or.inr rfl⟩)

public theorem sibling_retag_separates :
    let stacked := [StackedBorrows.Action.retag 0, .retag 0, .write 1 13]
    let tree := [TreeBorrows.Action.retag TreeBorrows.Tag.root .mutable,
      .retag TreeBorrows.Tag.root .mutable, .write [1] 13]
    StackedBorrows.AdmittedTrace stacked ∧
    StackedBorrows.run (StackedBorrows.State.initial 10) stacked =
      ([.retagged 1, .retagged 2], .error (.noGrantingItem 1)) ∧
    ((TreeBorrows.State.initial 10).run tree).toOption.map
      (fun (state, observations) => (state.value, observations)) =
      some (13, [.retagged [1], .retagged [2], .written]) :=
  ⟨rfl, rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.BorrowRelation
