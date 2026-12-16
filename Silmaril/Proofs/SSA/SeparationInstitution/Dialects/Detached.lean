module

public import Silmaril.SSA.SeparationInstitution.Dialects.Examples.Defs
public import Silmaril.SSA.SeparationInstitution.Dialects.Programs

/-!
The detached child can have two free locks at once. Since both
invariants are empty and the trees use no heap operations, keep
every cell with the original owner across every synchronization.
-/

public section
namespace Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Examples

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Dialects
open scoped ProdAlg

variable {X : Type}

private inductive SyncTree : Code X → Prop
  | ret (x : X) : SyncTree (Tree.ret x)
  | node {a : Actions.Act} {κ : Actions.R a → Code X} :
      a.kind.isRight → (∀ r, SyncTree (κ r)) → SyncTree (SSA.Tree.node a κ)

private theorem invert {c : Code X} {a : Actions.Act} {κ : Actions.R a → Code X}
    (ht : SyncTree c) (eq : c = SSA.Tree.node a κ) : a.kind.isRight ∧ ∀ r, SyncTree (κ r) := by
  cases ht with
  | ret x => exact (Tree.ret_ne_node _ _ _ eq).elim
  | node tag cont =>
    cases Tree.node_act_inj eq
    cases Tree.node_inj eq
    exact ⟨tag, cont⟩

variable [Nominal Nat X] {σ τ : State X} {h h' : Store} {i : Thr Nat}

private def SyncPool (σ : State X) : Prop := ∀ i c, σ.tree i = some c → SyncTree c

private theorem SyncPool.resume {a : Actions.Act} {κ : Actions.R a → Code X}
    (all : SyncPool σ) (ht : σ.tree i = some (SSA.Tree.node a κ)) (r : Actions.R a) :
    SyncPool (σ.setTree i (κ r)) := by
  intro j c hc
  by_cases e : j = i
  · subst j
    rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (continuation ht r)] at hc
    cases hc
    exact (invert (all _ _ ht) rfl).2 r
  · rw [St.tree_setTree_of_ne e] at hc
    exact all _ _ hc

private theorem SyncPool.step {e : Event Slot} (all : SyncPool σ)
    (step : Issue (fun _ => false) σ h e τ h') : (∃ t op, e = .sync t op) ∧ SyncPool τ := by
  cases step with
  | read ht | write ht | alloc ht _ _ _ _ | free ht | choice ht =>
    have bad := (invert (all _ _ ht) rfl).1
    contradiction
  | cas no => contradiction
  | finish => exact ⟨⟨_, _, rfl⟩, all⟩
  | @newLock i l κ ht _ _ => exact ⟨⟨_, _, rfl⟩, all.resume ht l⟩
  | acquire ht _ | release ht _ | destroy ht _ => exact ⟨⟨_, _, rfl⟩, all.resume ht .unit⟩
  | detach ht _ =>
    refine ⟨⟨_, _, rfl⟩, fun j c hc => ?_⟩
    rw [St.tree_detach] at hc
    exact all.resume ht .unit j c hc
  | @join i a κ ht _ =>
    refine ⟨⟨_, _, rfl⟩, fun j c hc => ?_⟩
    by_cases e : j = .inl a
    · subst j
      rw [St.tree_dropThr_self] at hc
      contradiction
    · rw [St.tree_dropThr_of_ne e] at hc
      exact all.resume ht .unit j c hc
  | @fork i a κ ht _ _ =>
    refine ⟨⟨_, _, rfl⟩, fun j c hc => ?_⟩
    by_cases e : j = .inl a
    · subst j
      rw [St.tree_addThr_self _ _ (continuation ht (.inr .unit))] at hc
      cases hc
      exact (invert (all _ _ ht) rfl).2 (.inr .unit)
    · rw [St.tree_addThr_of_ne e] at hc
      exact all.resume ht (.inl a) j c hc

private theorem SyncPool.owns {es : List (Event Slot)} (o : Owners) (all : SyncPool σ)
    (log : Schedule (fun _ => false) σ h es τ h') : Owns o es o := by
  induction log with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨⟨_, _, rfl⟩, next⟩ := all.step step
    exact .sync (fun _ => Or.inl rfl) (ih next)

private theorem detached_tree : SyncTree (Tree.forget ((Dynamic.program Nat).den PUnit.unit)) := by
  simp only [Dynamic.program, Dynamic.child, CTm.den_fork, CTm.den_detach, CTm.den_newlock,
    CTm.den_destroy, Tree.bind_node]
  erw [Tree.forget_node]
  refine .node rfl fun b => ?_
  cases b with
  | inl j =>
    simp only [Sum.elim_inl]
    erw [Tree.forget_node]
    refine .node rfl fun _ => ?_
    simp only [CTm.den]
    erw [Tree.forget_ret]
    exact .ret _
  | inr u =>
    simp only [Sum.elim_inr]
    repeat'
      erw [Tree.forget_node]
      refine SyncTree.node rfl fun _ => ?_
    simp only [CTm.den, Tree.stopT]
    erw [Tree.ret_bind, Tree.thrOp_bind, Tree.forget_node]
    exact .node rfl (fun y => PEmpty.elim y)

theorem detached_program (b : Base) (p : Option RacePolicy) :
    Program b p regionPool (Dynamic.program Nat) (fun γ => entry ((obsA T [] ⊤ ∅).sat γ))
      (fun _ => Machine.plus (exitPostT (Assn.emp : CAssn T [.unit]))) := by
  have hr := Dynamic.program_total Nat
  unfold Dynamic.finish at hr
  rw [← Std.star_emp (obsA T [.unit] ⊤ ∅)] at hr
  refine (total hr).1.all_words ?_
  intro γ _ _ _ w _
  cases γ
  have inv : SyncPool (regionPool (Dynamic.program Nat) PUnit.unit) := by
    intro i c ht
    have hi := St.mem_threads.mpr ⟨_, ht⟩
    rw [regionPool, St.threads_init, Finset.mem_singleton] at hi
    subst i
    rw [regionPool, St.tree_init_main ⟨_, Tree.forget_supports ((Dynamic.program Nat).supports_den _)⟩] at ht
    cases ht
    exact detached_tree
  refine drf_of_owned fun _ ⟨_, _, log⟩ _ => ?_
  exact ⟨_, _, inv.owns (fun _ => .thread 0) log⟩

end Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Examples
