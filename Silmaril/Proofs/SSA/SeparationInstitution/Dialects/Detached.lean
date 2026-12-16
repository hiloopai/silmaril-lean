module

public import Silmaril.SSA.SeparationInstitution.Dialects.Examples.Defs
public import Silmaril.SSA.SeparationInstitution.Dialects.Programs
import Silmaril.SSA.MemoryDialects.Litmus.Thms

/-!
The detached child can have two free locks at once. Since both
invariants are empty and the trees use no heap operations, keep
every cell with the original owner across every synchronization.
-/

public section
noncomputable section
namespace Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Examples

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Dialects
open Silmaril.SSA.SeparationInstitution.Dialects.Examples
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

private theorem tree_next {a : Actions.Act} {κ : Actions.R a → Code X}
    (ht : σ.tree i = some (SSA.Tree.node a κ)) (r : Actions.R a) :
    (σ.setTree i (κ r)).tree i = some (κ r) :=
  St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (continuation ht r)

private theorem SyncPool.resume {a : Actions.Act} {κ : Actions.R a → Code X}
    (all : SyncPool σ) (ht : σ.tree i = some (SSA.Tree.node a κ)) (r : Actions.R a) :
    SyncPool (σ.setTree i (κ r)) := by
  intro j c hc
  by_cases e : j = i
  · subst j
    rw [tree_next ht r] at hc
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

private abbrev UCode := Code (I.lab (.arr .unit))

-- Extract the continuations of the erased annotated program for both proofs.
private def stopped : UCode := SSA.Tree.node ⟨.inr .stop, PUnit.unit⟩ PEmpty.elim

private def destroyOuter (a : Nat) : UCode := SSA.Tree.node ⟨.inr .destroy, a⟩ fun _ => stopped

private def destroyBoth (a b : Nat) : UCode :=
  SSA.Tree.node ⟨.inr .destroy, b⟩ fun _ => destroyOuter a

private def inner (a : Nat) : UCode := SSA.Tree.node ⟨.inr .newlock, PUnit.unit⟩ (destroyBoth a)

private def outer : UCode := SSA.Tree.node ⟨.inr .newlock, PUnit.unit⟩ inner

private def spawned : Nat ⊕ PUnit → UCode
  | .inl j => SSA.Tree.node ⟨.inr .detach, j⟩ fun _ => Tree.ret PUnit.unit
  | .inr _ => outer

private theorem shape :
    Tree.forget ((Dynamic.program Nat).den PUnit.unit) = SSA.Tree.node ⟨.inr .fork, PUnit.unit⟩ spawned := by
  simp only [Dynamic.program, Dynamic.child, CTm.den_fork, CTm.den_detach, CTm.den_newlock,
    CTm.den_destroy, Tree.bind_node]
  erw [Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  cases b with
  | inl j =>
    simp only [Sum.elim_inl, spawned]
    erw [Tree.forget_node, SSA.Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    simp only [CTm.den, Model.val]
    erw [Tree.forget_ret]
  | inr u =>
    simp only [Sum.elim_inr, spawned, outer]
    repeat'
      erw [Tree.forget_node]
      try erw [SSA.Std.val_var_s]
      try erw [SSA.Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext x
    simp only [CTm.den, Tree.stopT]
    erw [Tree.ret_bind, Tree.thrOp_bind, Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext y
    exact PEmpty.elim y

private theorem detached_tree : SyncTree (Tree.forget ((Dynamic.program Nat).den PUnit.unit)) := by
  rw [shape]
  refine .node rfl fun b => ?_
  cases b with
  | inl j => exact .node rfl fun _ => .ret _
  | inr u =>
    exact .node rfl fun _ => .node rfl fun _ => .node rfl fun _ =>
      .node rfl fun _ => .node rfl (fun y => PEmpty.elim y)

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

private theorem path (w : Store) (j : Nat) {a b : Nat} (ne : a ≠ b) :
    ∃ z, (sc Slot).Path (start w) (detachedLog j a b) z ∧ z.control.done := by
  simp [← replay_iff, start, detachedLog, World.replay?, World.issue?, World.initial,
    Control.initial, Control.step, Thread.live, Control.done, Function.update_apply, ne, ne.symm]
  intro t
  split_ifs <;> rfl

private theorem schedule (w : Store) :
    ∃ j a b τ, a ≠ b ∧
      Schedule (fun _ => false) (regionPool (Dynamic.program Nat) PUnit.unit) w (detachedLog j a b) τ w ∧
      τ.Done PUnit.unit := by
  let σ₀ := regionPool (Dynamic.program Nat) PUnit.unit
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (α := Nat) (supp σ₀ ∪ supp w)
  let kid : Thr Nat := .inl j
  let σ₁ := (σ₀.setTree Thr.main (spawned (.inl j))).addThr j outer
  let σ₂ := (σ₁.setTree Thr.main (Tree.ret PUnit.unit)).detach j
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (α := Nat) (supp σ₂ ∪ supp w)
  let σ₃ := (σ₂.setTree kid (inner a)).setLock a .free
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (α := Nat) (insert a (supp σ₃ ∪ supp w))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hj ha hb
  let σ₄ := (σ₃.setTree kid (destroyBoth a b)).setLock b .free
  let σ₅ := (σ₄.setTree kid (destroyOuter a)).dropLock b
  let σ₆ := (σ₅.setTree kid stopped).dropLock a
  have ne : Thr.main ≠ kid := fun bad => nomatch bad
  have init := (St.tree_init_main ⟨_, Tree.forget_supports ((Dynamic.program Nat).supports_den _)⟩).trans
    (congrArg some shape)
  have m₁ : σ₁.tree Thr.main = some (spawned (.inl j)) := by
    unfold σ₁
    rw [St.tree_addThr_of_ne ne]
    exact tree_next init (.inl j)
  unfold spawned at m₁
  have m₂ : σ₂.tree Thr.main = some (Tree.ret PUnit.unit) := by
    unfold σ₂
    rw [St.tree_detach]
    exact tree_next m₁ .unit
  have t₂ : σ₂.tree kid = some outer := by
    unfold σ₂
    rw [St.tree_detach, St.tree_setTree_of_ne ne.symm]
    exact St.tree_addThr_self _ _ (continuation init (.inr .unit))
  unfold outer at t₂
  have t₃ : σ₃.tree kid = some (inner a) := tree_next t₂ a
  unfold inner at t₃
  have t₄ : σ₄.tree kid = some (destroyBoth a b) := tree_next t₃ b
  unfold destroyBoth at t₄
  have t₅ : σ₅.tree kid = some (destroyOuter a) := tree_next t₄ .unit
  unfold destroyOuter at t₅
  have t₆ : σ₆.tree kid = some stopped := tree_next t₅ .unit
  have freeB : σ₄.lk.val b = some .free := by simp [σ₄, St.lk_setLock]
  have freeA : σ₅.lk.val a = some .free := by
    simp [σ₅, σ₄, σ₃, St.lk_setTree, St.lk_dropLock, St.lk_setLock, Ne.symm hb.1]
  refine ⟨j, a, b, σ₆, Ne.symm hb.1, ?_, ?_⟩
  · refine .cons (.fork init hj.1 hj.2) ?_
    refine .cons (.detach m₁ (St.joinable_iff.mpr (St.mode_addThr_self ..))) ?_
    refine .cons (.finish m₂ (ended_ret _)) ?_
    refine .cons (.newLock t₂ ha.1 ha.2) ?_
    refine .cons (.newLock t₃ hb.2.1 hb.2.2) ?_
    refine .cons (.destroy t₄ freeB) ?_
    refine .cons (.destroy t₅ freeA) ?_
    exact .cons (.finish t₆ (ended_stop _)) .nil
  · have main : σ₆.tree Thr.main = some (Tree.ret PUnit.unit) := by
      simp only [σ₆, σ₅, σ₄, σ₃, St.tree_dropLock, St.tree_setLock, St.tree_setTree_of_ne ne, m₂]
    have dom : σ₆.thr.dom = {j} := by
      simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, σ₀, regionPool, St.thr_dropLock, St.thr_setLock,
        St.thr_dom_setTree, St.thr_dom_detach, St.thr_dom_addThr, St.thr_init, FMap.empty]
    refine ⟨Option.some.inj main, fun x e hx => ?_⟩
    have mem := (σ₆.thr.hdom x).mpr (by rw [hx]; exact Option.some_ne_none _)
    rw [dom, Finset.mem_singleton] at mem
    subst x
    simp only [kid, St.tree, hx, Option.map_some, Option.some.injEq] at t₆
    rw [t₆]
    exact ended_stop _

theorem detached_runs (w : Store) :
    let σ := regionPool (Dynamic.program Nat) PUnit.unit
    ∃ j a b τ z, let es := detachedLog j a b
      a ≠ b ∧ Schedule (fun _ => false) σ w es τ w ∧ τ.Done PUnit.unit ∧ z.control.done ∧
        (∀ (m : Base) (p : Option RacePolicy), m.observe p (start w) es z) ∧
        Guarantee σ w w (Machine.plus (exitPostT (Assn.emp : CAssn T [.unit]))) (fun _ => false) es τ w z := by
  obtain ⟨j, a, b, τ, ne, log, done⟩ := schedule w
  obtain ⟨z, obs, retired⟩ := path w j ne
  refine ⟨j, a, b, τ, z, ne, log, done, retired, fun m p => m.of_sc p obs, ?_⟩
  exact program_iff.mp (detached_program .sc none) PUnit.unit SepAlg.emp ⟨rfl, rfl⟩ w w
    (SepAlg.join_comm (SepAlg.join_emp w)) _ _ _ _ log obs

end Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Examples
