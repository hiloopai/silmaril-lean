module

public import Silmaril.SSA.MemoryDialects.Typed.Examples.Defs
import Silmaril.SSA.MemoryDialects.Litmus.Thms

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.Typed.Examples

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed
open Silmaril.SSA.MemoryDialects.Typed.Examples

noncomputable section

private def stop : Code Value :=
  SSA.Tree.node ⟨.inr .stop, PUnit.unit⟩ fun b => PEmpty.elim b

private def cleanup (a : Nat) (v : Value) : Code Value :=
  SSA.Tree.node ⟨.inl (.inl .free), a⟩ fun _ => SSA.Tree.ret v

private def readBack (a : Nat) : Code Value :=
  SSA.Tree.node ⟨.inl (.inl .read), a⟩ (cleanup a)

private def handoff (a : Nat) : Nat ⊕ PUnit → Code Value
  | .inl j => SSA.Tree.node ⟨.inr .join, j⟩ fun _ => readBack a
  | .inr _ => SSA.Tree.node ⟨.inl (.inl .write), (a, Val.num 1)⟩ fun _ => stop

private def spawn (a : Nat) : Code Value :=
  SSA.Tree.node ⟨.inr .fork, PUnit.unit⟩ (handoff a)

private theorem den_op {Γ : Ctx SSA.Std.sig} {l : SSA.Std.sig.LTy}
    (f : SSA.Std.sig.EOp) (v : Tm SSA.Std.sig .pure Γ (SSA.Std.sig.esrc f))
    (r : CTm T (SSA.Std.sig.etrg f :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.op f v r).den γ =
      SSA.Tree.node (⟨.inl (.inl f), I.val v γ⟩ : (thrSigF Nat T.Fml I.sig).Act) fun b => r.den (γ, b) := by
  rw [CTm.den]
  unfold Model.act actT SSA.Tree.op
  erw [SSA.Tree.thrF_node, SSA.Tree.bind_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  erw [SSA.Tree.thrF_ret, SSA.Tree.ret_bind]

private theorem passing_shape :
    passing = SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 0⟩ spawn := by
  simp only [passing, SSA.Std.prog1, SSA.Std.child1, den_op, CTm.den_fork, CTm.den_join,
    SSA.Tree.bind_node]
  erw [SSA.Std.val_numT]
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  unfold spawn
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  cases b <;> simp only [handoff, Sum.elim_inl, Sum.elim_inr] <;> erw [SSA.Tree.forget_node]
  · erw [SSA.Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    unfold readBack
    erw [SSA.Tree.forget_node, SSA.Std.val_var_s, SSA.Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext v
    unfold cleanup
    erw [SSA.Tree.forget_node, SSA.Std.val_var_s, SSA.Std.val_var_s, SSA.Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext w
    simp only [CTm.den, Model.val, Model.var]
    erw [SSA.Tree.forget_ret]
  · erw [SSA.Std.val_pair, SSA.Std.val_var_z, SSA.Std.val_numT]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    simp only [CTm.den, SSA.Tree.stopT]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext w
    exact PEmpty.elim w

theorem passing_guarded : Guarded true true passing := by
  rw [passing_shape]
  refine .node (fun _ => rfl) fun a => ?_
  refine .node (fun _ => rfl) fun b => ?_
  cases b with
  | inl j =>
    refine .node (fun no => Bool.noConfusion no) fun _ => ?_
    refine .node (fun _ => rfl) fun v => ?_
    exact .node (fun _ => rfl) fun _ => .ended (ended_ret v) (fun _ => rfl)
  | inr _ =>
    exact .node (fun _ => rfl) fun _ => .ended (ended_stop _) (fun _ => rfl)

private def afterRead (a l j : Nat) (v : Value) : Code Value :=
  SSA.Tree.node ⟨.inr .release, l⟩ fun _ =>
    SSA.Tree.node ⟨.inr .join, j⟩ fun _ =>
      SSA.Tree.node ⟨.inr .destroy, l⟩ fun _ => cleanup a v

private def locked (a l : Nat) : Nat ⊕ PUnit → Code Value
  | .inl j => SSA.Tree.node ⟨.inr .acquire, l⟩ fun _ =>
      SSA.Tree.node ⟨.inl (.inl .read), a⟩ (afterRead a l j)
  | .inr _ => SSA.Tree.node ⟨.inr .acquire, l⟩ fun _ =>
      SSA.Tree.node ⟨.inl (.inl .write), (a, Val.num 1)⟩ fun _ =>
        SSA.Tree.node ⟨.inr .release, l⟩ fun _ => stop

private def mutex (a : Nat) : Code Value :=
  SSA.Tree.node ⟨.inr .newlock, PUnit.unit⟩ fun l =>
    SSA.Tree.node ⟨.inr .fork, PUnit.unit⟩ (locked a l)

private theorem locking_shape :
    locking = SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 0⟩ mutex := by
  simp only [locking, SSA.Std.prog2, SSA.Std.child2, SSA.Std.rest2, den_op,
    CTm.den_fork, CTm.den_join, CTm.den_newlock, CTm.den_acquire, CTm.den_release,
    CTm.den_destroy, SSA.Tree.bind_node]
  erw [SSA.Std.val_numT, SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  unfold mutex
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext l
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  cases b <;> simp only [locked, Sum.elim_inl, Sum.elim_inr]
  · unfold afterRead cleanup
    repeat'
      erw [SSA.Tree.forget_node]
      repeat' erw [SSA.Std.val_var_s]
      try erw [SSA.Std.val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext x
    simp only [CTm.den, Model.val, Model.var]
    erw [SSA.Tree.forget_ret]
  · erw [SSA.Tree.forget_node, SSA.Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    erw [SSA.Tree.forget_node, SSA.Std.val_pair, SSA.Std.val_var_s, SSA.Std.val_var_z,
      SSA.Std.val_numT]
    refine congrArg (SSA.Tree.node _) ?_
    funext w
    erw [SSA.Tree.forget_node, SSA.Std.val_var_s, SSA.Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext z
    simp only [CTm.den, SSA.Tree.stopT]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext y
    exact PEmpty.elim y

theorem locking_guarded : Guarded false true locking := by
  rw [locking_shape]
  refine .node (fun _ => rfl) fun a => ?_
  refine .node (fun _ => rfl) fun l => ?_
  refine .node (fun no => Bool.noConfusion no) fun b => ?_
  cases b with
  | inl j =>
    refine .node (fun no => Bool.noConfusion no) fun _ => ?_
    refine .node (fun _ => rfl) fun v => ?_
    refine .node (fun _ => rfl) fun _ => ?_
    refine .node (fun no => Bool.noConfusion no) fun _ => ?_
    refine .node (fun no => Bool.noConfusion no) fun _ => ?_
    exact .node (fun _ => rfl) fun _ => .ended (ended_ret v) (fun _ => rfl)
  | inr _ =>
    refine .node (fun no => Bool.noConfusion no) fun _ => ?_
    refine .node (fun _ => rfl) fun _ => ?_
    exact .node (fun _ => rfl) fun _ => .ended (ended_stop _) (fun no => no)

private theorem pass_path (a j : Nat) :
    ∃ s, (sc Slot).Path (start SSA.Heap.empty) (passingLog a j) s ∧ s.control.done := by
  rw [show (start SSA.Heap.empty) = World.initial (fun _ => none) from rfl]
  simp [← replay_iff, passingLog, World.replay?, World.issue?, World.initial, World.put,
    Control.initial, Control.step, Thread.live, Access.accepts, Access.effect, Control.done,
    Function.update_apply]
  intro t
  split_ifs <;> rfl

private theorem lock_path (a l j : Nat) (first : Bool) :
    ∃ s, (sc Slot).Path (start SSA.Heap.empty) (lockingLog a l j first) s ∧ s.control.done := by
  rw [show (start SSA.Heap.empty) = World.initial (fun _ => none) from rfl]
  cases first <;> simp [← replay_iff, lockingLog, mainSection, childSection,
    World.replay?, World.issue?, World.initial, World.put,
    Control.initial, Control.step, Thread.live, Access.accepts, Access.effect, Control.done,
    Function.update_apply]
  all_goals intro t
  all_goals split_ifs <;> rfl

theorem cas_does_not_publish :
    (scObs flagStart).feasible flagLog ∧ Race .conflicts flagLog := by
  refine ⟨⟨(flagStart.replay? flagLog).getD flagStart, replay_iff.mp rfl⟩, ?_⟩
  by_contra hn
  exact Bool.noConfusion ((raceFree_iff ..).mpr hn)

private theorem resume {σ : State Value} {i : Thr Nat} {a : Actions.Act}
    {κ : Actions.R a → Code Value} (ht : σ.tree i = some (SSA.Tree.node a κ)) (b : Actions.R a) :
    (σ.setTree i (κ b)).tree i = some (κ b) :=
  St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (continuation ht b)

private theorem done {σ : State Value} {v : Value}
    (main : σ.tree Thr.main = some (SSA.Tree.ret v)) (alone : σ.thr.dom = ∅) : σ.Done v := by
  refine ⟨Option.some.inj main, fun a _ ha => ?_⟩
  have hm := (σ.thr.hdom a).mpr (by rw [ha]; exact Option.some_ne_none _)
  simp [alone] at hm

private theorem erased (a : Nat) :
    (((SSA.Heap.empty : Store).set a (.num 0)).set a (.num 1)).erase a = SSA.Heap.empty := by
  apply SSA.Heap.ext_val
  funext x
  by_cases e : x = a <;> simp [SSA.Heap.erase, SSA.Heap.set_val, SSA.Heap.empty, e]

private theorem pass_schedule :
    ∃ a j σ h, Schedule (fun _ => false) (St.init passing) SSA.Heap.empty (passingLog a j) σ h ∧
      σ.Done (Val.num 1) ∧ h = SSA.Heap.empty := by
  have hs : HasSupp passing :=
    ⟨_, SSA.Tree.forget_supports ((SSA.Std.prog1 (𝔸 := Nat)).supports_den PUnit.unit)⟩
  let σ₀ := St.init passing
  let h₀ : Store := SSA.Heap.empty
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (α := Nat) (supp σ₀ ∪ supp h₀)
  simp only [Finset.mem_union, not_or] at ha
  let σ₁ := σ₀.setTree Thr.main (spawn a)
  let h₁ := h₀.set a (.num 0)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (α := Nat) (supp σ₁ ∪ supp h₁)
  simp only [Finset.mem_union, not_or] at hj
  let child : Thr Nat := .inl j
  let σ₂ := (σ₁.setTree Thr.main (handoff a (.inl j))).addThr j (handoff a (.inr .unit))
  let σ₃ := σ₂.setTree child stop
  let σ₄ := (σ₃.setTree Thr.main (readBack a)).dropThr j
  let σ₅ := σ₄.setTree Thr.main (cleanup a (.num 1))
  let σ₆ := σ₅.setTree Thr.main (SSA.Tree.ret (.num 1))
  have ne : Thr.main ≠ child := fun bad => nomatch bad
  have t₀ := (St.tree_init_main hs).trans (congrArg some passing_shape)
  have t₁ : σ₁.tree Thr.main = some (spawn a) := resume t₀ a
  unfold spawn at t₁
  have t₂ : σ₂.tree child = some (handoff a (.inr .unit)) :=
    St.tree_addThr_self _ _ (continuation t₁ (.inr .unit))
  unfold handoff at t₂
  have t₃ : σ₃.tree child = some stop := resume t₂ .unit
  have m₃ : σ₃.tree Thr.main = some (handoff a (.inl j)) := by
    unfold σ₃ σ₂
    rw [St.tree_setTree_of_ne ne, St.tree_addThr_of_ne ne]
    exact resume t₁ (.inl j)
  unfold handoff at m₃
  have ready : σ₃.JoinReady j := by
    refine St.joinReady_iff.mpr ⟨?_, stop, t₃, ended_stop _⟩
    simp only [σ₃, σ₂, St.mode_setTree, St.mode_addThr_self]
  have t₄ : σ₄.tree Thr.main = some (readBack a) := by
    unfold σ₄
    rw [St.tree_dropThr_of_ne ne]
    exact resume m₃ .unit
  unfold readBack at t₄
  have t₅ : σ₅.tree Thr.main = some (cleanup a (.num 1)) := resume t₄ (.num 1)
  unfold cleanup at t₅
  have t₆ : σ₆.tree Thr.main = some (SSA.Tree.ret (.num 1)) := resume t₅ .unit
  refine ⟨a, j, σ₆, (h₁.set a (.num 1)).erase a, ?_, done t₆ ?_, erased a⟩
  · refine .cons (.alloc t₀ rfl ha.1 ha.2 (by simp [Val.supp_num])) ?_
    refine .cons (.fork t₁ hj.1 hj.2) ?_
    refine .cons (.write t₂) ?_
    refine .cons (.finish t₃ (ended_stop _)) ?_
    refine .cons (.join m₃ ready) ?_
    refine .cons (.read t₄) ?_
    refine .cons (.free t₅) ?_
    exact .cons (.finish t₆ (ended_ret _)) .nil
  · simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, σ₀, St.thr_dom_setTree, St.thr_dom_dropThr,
      St.thr_dom_addThr, St.thr_init, FMap.empty]

private theorem chain {σ τ υ : State Value} {h g w : Store} {xs ys}
    (left : Schedule (fun _ => false) σ h xs τ g) (right : Schedule (fun _ => false) τ g ys υ w) :
    Schedule (fun _ => false) σ h (xs ++ ys) υ w := by
  induction left with
  | nil => exact right
  | cons issue _ ih => exact .cons issue (ih right)

private structure Both (σ : State Value) (l j : Nat) (ls : LockSt) (m c : Code Value) : Prop where
  main : σ.tree Thr.main = some m
  child : σ.tree (.inl j) = some c
  dom : σ.thr.dom = {j}
  mode : σ.mode j = some .joinable
  lock : σ.lk.val l = some ls

variable {σ : State Value} {l j a : Nat} {ls : LockSt} {m c : Code Value}
  {k : Actions.Act} {κ : Actions.R k → Code Value}

private theorem distinct (j : Nat) : Thr.main ≠ Sum.inl j := fun bad => nomatch bad

private theorem Both.mainStep (ok : Both σ l j ls (SSA.Tree.node k κ) c) (r : Actions.R k) :
    Both (σ.setTree Thr.main (κ r)) l j ls (κ r) c :=
  ⟨resume ok.main r, by rw [St.tree_setTree_of_ne (distinct j).symm, ok.child],
    by rw [St.thr_dom_setTree, ok.dom], by rw [St.mode_setTree, ok.mode],
    by rw [St.lk_setTree, ok.lock]⟩

private theorem Both.childStep (ok : Both σ l j ls m (SSA.Tree.node k κ)) (r : Actions.R k) :
    Both (σ.setTree (.inl j) (κ r)) l j ls m (κ r) :=
  ⟨by rw [St.tree_setTree_of_ne (distinct j), ok.main], resume ok.child r,
    by rw [St.thr_dom_setTree, ok.dom], by rw [St.mode_setTree, ok.mode],
    by rw [St.lk_setTree, ok.lock]⟩

private theorem Both.set (ok : Both σ l j ls m c) (st : LockSt) :
    Both (σ.setLock l st) l j st m c :=
  ⟨ok.main, ok.child, ok.dom, ok.mode, by rw [St.lk_setLock, FMap.val_insert_self]⟩

private def joining (a l j v : Nat) : Code Value :=
  SSA.Tree.node ⟨.inr .join, j⟩ fun _ =>
    SSA.Tree.node ⟨.inr .destroy, l⟩ fun _ => cleanup a (.num v)

private theorem Both.read (ok : Both σ l j .free (locked a l (.inl j)) c) (v : Nat) (h : Store) :
    ∃ τ, Schedule (fun _ => false) σ h (mainSection a l v) τ h ∧
      Both τ l j .free (joining a l j v) c := by
  unfold locked at ok
  have x := (ok.mainStep PUnit.unit).set .held
  have y := x.mainStep (Val.num v)
  unfold afterRead at y
  have z := (y.mainStep PUnit.unit).set .free
  refine ⟨_, ?_, z⟩
  exact .cons (.acquire ok.main ok.lock) (.cons (.read x.main)
    (.cons (.release y.main y.lock) .nil))

private theorem Both.write (ok : Both σ l j .free m (locked a l (.inr .unit))) (h : Store) :
    ∃ τ, Schedule (fun _ => false) σ h (childSection a l j) τ (h.set a (.num 1)) ∧
      Both τ l j .free m stop := by
  unfold locked at ok
  have x := (ok.childStep PUnit.unit).set .held
  have y := x.childStep PUnit.unit
  have z := (y.childStep PUnit.unit).set .free
  refine ⟨_, ?_, z⟩
  exact .cons (.acquire ok.child ok.lock) (.cons (.write x.child)
    (.cons (.release y.child y.lock) .nil))

private theorem Both.sections (ok : Both σ l j .free (locked a l (.inl j)) (locked a l (.inr .unit)))
    (first : Bool) (h : Store) :
    ∃ τ, Schedule (fun _ => false) σ h
      (if first then childSection a l j ++ mainSection a l 1
        else mainSection a l 0 ++ childSection a l j) τ (h.set a (.num 1)) ∧
      Both τ l j .free (joining a l j first.toNat) stop := by
  cases first
  · obtain ⟨_, r, mid⟩ := ok.read 0 h
    obtain ⟨_, w, out⟩ := mid.write h
    exact ⟨_, chain r w, out⟩
  · obtain ⟨_, w, mid⟩ := ok.write h
    obtain ⟨_, r, out⟩ := mid.read 1 (h.set a (.num 1))
    exact ⟨_, chain w r, out⟩

private theorem Both.finish (v : Nat) (ok : Both σ l j .free (joining a l j v) stop) (h : Store) :
    ∃ τ, Schedule (fun _ => false) σ h
      [.sync (j + 1) .finish, .sync 0 (.join (j + 1)), .sync 0 (.destroy l),
       .cell 0 a (.write none), .sync 0 .finish] τ (h.erase a) ∧ τ.Done (.num v) := by
  have ready := St.joinReady_iff.mpr ⟨ok.mode, stop, ok.child, ended_stop _⟩
  let d : Code Value := SSA.Tree.node ⟨.inr .destroy, l⟩ fun _ => cleanup a (.num v)
  let σ₁ := (σ.setTree Thr.main d).dropThr j
  let σ₂ := (σ₁.setTree Thr.main (cleanup a (.num v))).dropLock l
  let σ₃ := σ₂.setTree Thr.main (SSA.Tree.ret (.num v))
  unfold joining at ok
  have t₁ : σ₁.tree Thr.main = some d := by
    unfold σ₁
    rw [St.tree_dropThr_of_ne (distinct j)]
    exact resume ok.main .unit
  unfold d at t₁
  have t₂ : σ₂.tree Thr.main = some (cleanup a (.num v)) := resume t₁ .unit
  unfold cleanup at t₂
  have t₃ : σ₃.tree Thr.main = some (SSA.Tree.ret (.num v)) := resume t₂ .unit
  have free : σ₁.lk.val l = some .free := by simp only [σ₁, St.lk_dropThr, St.lk_setTree, ok.lock]
  refine ⟨σ₃, ?_, done t₃ ?_⟩
  · refine .cons (.finish ok.child (ended_stop _)) ?_
    refine .cons (.join ok.main ready) ?_
    refine .cons (.destroy t₁ free) ?_
    refine .cons (.free t₂) ?_
    exact .cons (.finish t₃ (ended_ret _)) .nil
  · simp [σ₃, σ₂, σ₁, St.thr_dom_setTree, St.thr_dropLock, St.thr_dom_dropThr, ok.dom]

private theorem lock_schedule (first : Bool) :
    ∃ a l j σ h, Schedule (fun _ => false) (St.init locking) SSA.Heap.empty
      (lockingLog a l j first) σ h ∧ σ.Done (.num first.toNat) ∧ h = SSA.Heap.empty := by
  have hs : HasSupp locking :=
    ⟨_, SSA.Tree.forget_supports ((SSA.Std.prog2 (𝔸 := Nat)).supports_den PUnit.unit)⟩
  let σ₀ := St.init locking
  let h₀ : Store := SSA.Heap.empty
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (α := Nat) (supp σ₀ ∪ supp h₀)
  let σ₁ := σ₀.setTree Thr.main (mutex a)
  let h₁ := h₀.set a (.num 0)
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (α := Nat) (supp σ₁ ∪ supp h₁)
  let f : Code Value := SSA.Tree.node ⟨.inr .fork, PUnit.unit⟩ (locked a l)
  let σ₂ := (σ₁.setTree Thr.main f).setLock l .free
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (α := Nat) (supp σ₂ ∪ supp h₁)
  simp only [Finset.mem_union, not_or] at ha hl hj
  let σ₃ := (σ₂.setTree Thr.main (locked a l (.inl j))).addThr j (locked a l (.inr .unit))
  have t₀ := (St.tree_init_main hs).trans (congrArg some locking_shape)
  have t₁ : σ₁.tree Thr.main = some (mutex a) := resume t₀ a
  unfold mutex at t₁
  have t₂ : σ₂.tree Thr.main = some f := resume t₁ l
  unfold f at t₂
  have pair : Both σ₃ l j .free (locked a l (.inl j)) (locked a l (.inr .unit)) := by
    constructor
    · unfold σ₃
      rw [St.tree_addThr_of_ne (distinct j)]
      exact resume t₂ (.inl j)
    · exact St.tree_addThr_self _ _ (continuation t₂ (.inr .unit))
    · simp [σ₃, σ₂, σ₁, σ₀, St.thr_dom_setTree, St.thr_setLock, St.thr_dom_addThr,
        St.thr_init, FMap.empty]
    · exact St.mode_addThr_self ..
    · simp only [σ₃, σ₂, St.lk_addThr, St.lk_setTree, St.lk_setLock, FMap.val_insert_self]
  obtain ⟨_, middle, joined⟩ := pair.sections first h₁
  obtain ⟨σ', last, hd⟩ := joined.finish first.toNat (h₁.set a (.num 1))
  refine ⟨a, l, j, σ', (h₁.set a (.num 1)).erase a, ?_, hd, erased a⟩
  refine .cons (.alloc t₀ rfl ha.1 ha.2 (by simp [Val.supp_num])) ?_
  refine .cons (.newLock t₁ hl.1 hl.2) ?_
  exact .cons (.fork t₂ hj.1 hj.2) (chain middle last)
theorem passing_drf (h : Store) : DRF (fun _ => false) (St.init passing) h (start h) :=
  passing_guarded.drf ⟨_, SSA.Tree.forget_supports
    ((SSA.Std.prog1 (𝔸 := Nat)).supports_den PUnit.unit)⟩ h

theorem locking_drf (h : Store) : DRF (fun _ => false) (St.init locking) h (start h) :=
  locking_guarded.drf ⟨_, SSA.Tree.forget_supports
    ((SSA.Std.prog2 (𝔸 := Nat)).supports_den PUnit.unit)⟩ h

private theorem witness {code : Code Value} {Q : Set (Value × Store)}
    {es : List (Event Slot)} {n : Nat} {s : World Slot}
    (tr : I.M.withSched.Triple (SSA.run (St.init code)) {SSA.Heap.empty} Q)
    (drf : DRF (fun _ => false) (St.init code) SSA.Heap.empty (start SSA.Heap.empty))
    (log : Schedule (fun _ => false) (St.init code) SSA.Heap.empty es σ SSA.Heap.empty)
    (exit : σ.Done (.num n)) (path : (sc Slot).Path (start SSA.Heap.empty) es s)
    (done : s.control.done) : Witness code es n := by
  have sound : Sound _ SSA.Heap.empty _ := Silmaril.SSA.MemoryDialects.Typed.transfer tr (h := SSA.Heap.empty) rfl
  have proof := sound.program (SepAlg.join_emp SSA.Heap.empty) (decode_start _) drf log
    (Base.of_sc .ra (some .conflicts) path)
  exact ⟨σ, s, log, exit, done, fun b p => b.of_sc p path, proof.exits _ exit⟩

theorem passing_runs : ∃ a j, Witness passing (passingLog a j) 1 := by
  obtain ⟨a, j, _, _, log, exit, rfl⟩ := pass_schedule
  obtain ⟨_, path, done⟩ := pass_path a j
  exact ⟨a, j, witness SSA.Std.prog1_total.1 (passing_drf _) log exit path done⟩

theorem locking_runs (first : Bool) : ∃ a l j, Witness locking (lockingLog a l j first) first.toNat := by
  obtain ⟨a, l, j, _, _, log, exit, rfl⟩ := lock_schedule first
  obtain ⟨_, path, done⟩ := lock_path a l j first
  exact ⟨a, l, j, witness SSA.Std.prog2_total.1 (locking_drf _) log exit path done⟩

variable {h h' : Store} {es : List (Event Slot)} {s : World Slot} {b : Base}
  {p : Option RacePolicy} {v : Value}

theorem passing_returns (log : Schedule (fun _ => false) (St.init passing) h es σ h')
    (obs : b.observe p (start h) es s) (done : σ.Done v) : v = .num 1 := by
  have sound : Sound _ SSA.Heap.empty _ := Silmaril.SSA.MemoryDialects.Typed.transfer (SSA.Std.prog1_total (𝔸 := Nat)).1
    (h := SSA.Heap.empty) rfl
  have proof := sound.program (SepAlg.join_comm (SepAlg.join_emp h)) (decode_start h)
    (passing_drf h) log obs
  exact (SSA.Std.prog1_returns h).2.2.2 _ _ _ (proof.exits v done)

theorem locking_post (log : Schedule (fun _ => false) (St.init locking) h es σ h')
    (obs : b.observe p (start h) es s) :
    Guarantee (St.init locking) h h (Machine.plus (exitPostT SSA.Std.post2))
      (fun _ => false) es σ h' s := by
  have sound : Sound _ SSA.Heap.empty _ := Silmaril.SSA.MemoryDialects.Typed.transfer (SSA.Std.prog2_total (𝔸 := Nat)).1
    (h := SSA.Heap.empty) rfl
  exact sound.program (SepAlg.join_comm (SepAlg.join_emp h)) (decode_start h) (locking_drf h) log obs

end

/-! ## Bounding the result of the original lock example

Frame addresses remain mapped. Every mapped address outside the frame carries
a bit. The continuations of all pool threads preserve this invariant. -/

noncomputable section

private def Bit (v : Value) : Prop := v = .num 0 ∨ v = .num 1

private structure Bounded (frame : Finset Nat) (h : Store) : Prop where
  keep : frame ⊆ h.dom
  bits : ∀ a v, a ∉ frame → h.val a = some v → Bit v

variable {frame : Finset Nat} {h h' : Store}

private theorem Bounded.set (b : Bounded frame h) (a : Nat) {v : Value} (hv : Bit v) :
    Bounded frame (h.set a v) := by
  refine ⟨b.keep.trans (Finset.subset_insert _ _), fun x w hx hw => ?_⟩
  by_cases e : x = a
  · simp [SSA.Heap.set_val, e] at hw
    exact hw ▸ hv
  · exact b.bits x w hx (by simpa [SSA.Heap.set_val, e] using hw)

private theorem Bounded.erase (b : Bounded frame h) {a : Nat} (ha : a ∉ frame) :
    Bounded frame (h.erase a) := by
  refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun eq => ha (eq ▸ hx), b.keep hx⟩, fun x w hx hw => ?_⟩
  by_cases e : x = a
  · simp [SSA.Heap.erase, e] at hw
  · exact b.bits x w hx (by simpa [SSA.Heap.erase, e] using hw)

/-- Only steps of the actual standard machine can supply ordinary replies.
Scheduler nodes preserve the heap, and both fork continuations must be checked. -/
private def Supplies (a : Actions.Act) (b : Actions.R a) (h h' : Store) : Prop :=
  match a with
  | ⟨.inl k, arg⟩ => ∃ B, I.M.ActStep ⟨k, arg⟩ h B b h'
  | ⟨.inr _, _⟩ => h' = h

private def Outside (frame : Finset Nat) : Actions.Act → Prop
  | ⟨.inl (.inl .read), a⟩ => (show Nat from a) ∉ frame
  | _ => True

private inductive BitCode (frame : Finset Nat) : Code Value → Prop
  | ret {v} : Bit v → BitCode frame (SSA.Tree.ret v)
  | node {a : Actions.Act} {κ : Actions.R a → Code Value} :
      Outside frame a →
      (∀ b h h', Bounded frame h → Supplies a b h h' → Bounded frame h') →
      (∀ b h h', Bounded frame h → Supplies a b h h' → BitCode frame (κ b)) →
      BitCode frame (SSA.Tree.node a κ)

private theorem BitCode.step {a : Actions.Act} {κ : Actions.R a → Code Value} {b : Actions.R a}
    {c} (ok : BitCode frame c) (eq : c = SSA.Tree.node a κ) (inv : Bounded frame h)
    (reply : Supplies a b h h') : Bounded frame h' ∧ BitCode frame (κ b) := by
  cases ok with
  | ret _ => exact (SSA.Tree.ret_ne_node _ _ _ eq).elim
  | node _ keep cont =>
    cases SSA.Tree.node_act_inj eq
    cases SSA.Tree.node_inj eq
    exact ⟨keep _ _ _ inv reply, cont _ _ _ inv reply⟩

private theorem BitCode.control {k : ThrKind} {v : ThrKind.Arg Nat k}
    {κ : ThrKind.Ret Nat k → Code Value} (cont : ∀ b, BitCode frame (κ b)) :
    BitCode frame (SSA.Tree.node ⟨.inr k, v⟩ κ) :=
  .node trivial (fun _ _ _ ok eq => eq.symm ▸ ok) (fun b _ _ _ _ => cont b)

private theorem BitCode.alloc {κ : Nat → Code Value}
    (cont : ∀ a, a ∉ frame → BitCode frame (κ a)) :
    BitCode frame (SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 0⟩ κ) := by
  have both : ∀ (a : Nat) h h', Bounded frame h →
      Supplies ⟨.inl (.inl .alloc), Val.num 0⟩ a h h' → Bounded frame h' ∧ BitCode frame (κ a) := by
    rintro a h h' bh ⟨B, _, st, mem, sub, disj⟩
    obtain ⟨_, fresh, _, rfl⟩ := SSA.Std.alloc_mem (v := Val.num 0) st mem sub
      (by simp [Val.supp_num]) disj
    exact ⟨bh.set _ (.inl rfl), cont a (fun ha => fresh (h.dom_subset_supp (bh.keep ha)))⟩
  exact .node trivial (fun b _ _ bh hr => (both b _ _ bh hr).1) (fun b _ _ bh hr => (both b _ _ bh hr).2)

private theorem BitCode.read {a : Nat} (ha : a ∉ frame) {κ : Value → Code Value}
    (cont : ∀ b, Bit b → BitCode frame (κ b)) :
    BitCode frame (SSA.Tree.node ⟨.inl (.inl .read), a⟩ κ) := by
  have both : ∀ (b : Value) h h', Bounded frame h →
      Supplies ⟨.inl (.inl .read), a⟩ b h h' → Bounded frame h' ∧ BitCode frame (κ b) := by
    rintro b h h' bh ⟨B, _, st, mem, sub, _⟩
    cases eq : h.val a with
    | none =>
      change (h.val a).map _ = _ at st
      simp [eq] at st
    | some v =>
      obtain ⟨_, rfl, rfl⟩ := SSA.Std.read_mem eq st mem sub
      exact ⟨bh, cont _ (bh.bits _ _ ha eq)⟩
  exact .node ha (fun b _ _ bh hr => (both b _ _ bh hr).1) (fun b _ _ bh hr => (both b _ _ bh hr).2)

private theorem BitCode.write {a : Nat} {κ : PUnit → Code Value}
    (cont : BitCode frame (κ .unit)) :
    BitCode frame (SSA.Tree.node ⟨.inl (.inl .write), (a, Val.num 1)⟩ κ) := by
  refine .node trivial ?_ (fun _ _ _ _ _ => cont)
  rintro b h h' bh ⟨B, _, st, mem, sub, _⟩
  have ha : a ∈ h.dom := by
    by_contra hn
    change (if a ∈ h.dom then _ else none) = _ at st
    simp [hn] at st
  obtain ⟨_, rfl⟩ := SSA.Std.write_mem ha st mem sub
  exact bh.set _ (.inr rfl)

private theorem BitCode.free {a : Nat} (ha : a ∉ frame) {κ : PUnit → Code Value}
    (cont : BitCode frame (κ .unit)) :
    BitCode frame (SSA.Tree.node ⟨.inl (.inl .free), a⟩ κ) := by
  refine .node trivial ?_ (fun _ _ _ _ _ => cont)
  rintro b h h' bh ⟨B, _, st, mem, sub, _⟩
  have hd : a ∈ h.dom := by
    by_contra hn
    change (if a ∈ h.dom then _ else none) = _ at st
    simp [hn] at st
  obtain ⟨_, rfl⟩ := SSA.Std.free_mem hd st mem sub
  exact bh.erase ha

private theorem bit_locking : BitCode frame locking := by
  rw [locking_shape]
  refine BitCode.alloc fun a ha => ?_
  refine BitCode.control fun l => ?_
  refine BitCode.control fun branch => ?_
  cases branch with
  | inl j =>
    refine BitCode.control fun _ => BitCode.read ha fun v hv => ?_
    refine BitCode.control fun _ => BitCode.control fun _ => BitCode.control fun _ => ?_
    exact BitCode.free ha (.ret hv)
  | inr _ =>
    refine BitCode.control fun _ => BitCode.write (BitCode.control fun _ => ?_)
    exact BitCode.control fun e => PEmpty.elim e

variable {σ σ' : State Value} {i : Thr Nat} {B : Finset Nat}

private def AllBits (frame : Finset Nat) (σ : State Value) : Prop :=
  ∀ i c, σ.tree i = some c → BitCode frame c

private theorem AllBits.update {k : Actions.Act} {κ : Actions.R k → Code Value}
    (bits : AllBits frame σ) (ht : σ.tree i = some (SSA.Tree.node k κ)) {b : Actions.R k}
    (ok : BitCode frame (κ b)) : AllBits frame (σ.setTree i (κ b)) := by
  intro j c hc
  by_cases eq : j = i
  · subst j
    rw [resume ht b] at hc
    exact Option.some.inj hc ▸ ok
  · rw [St.tree_setTree_of_ne eq] at hc
    exact bits j c hc

private theorem AllBits.sync {k : ThrKind} {v : ThrKind.Arg Nat k}
    {κ : ThrKind.Ret Nat k → Code Value}
    (bits : AllBits frame σ) (bh : Bounded frame h) (ht : σ.tree i = some (SSA.Tree.node ⟨.inr k, v⟩ κ))
    (b : ThrKind.Ret Nat k) : AllBits frame (σ.setTree i (κ b)) :=
  bits.update ht ((bits i _ ht).step (a := ⟨.inr k, v⟩) (h' := h) (b := b) rfl bh rfl).2

private theorem AllBits.preserve (bits : AllBits frame σ) (bh : Bounded frame h)
    (step : I.M.PoolStep σ h B σ' h') : AllBits frame σ' ∧ Bounded frame h' := by
  cases step with
  | base ht act _ =>
    obtain ⟨bh', ok⟩ := (bits _ _ ht).step rfl bh ⟨_, act⟩
    exact ⟨bits.update ht ok, bh'⟩
  | @fork i κ _ a ht _ _ =>
    refine ⟨fun j c hc => ?_, bh⟩
    by_cases eq : j = .inl a
    · subst j
      rw [St.tree_addThr_self _ _ (continuation ht (.inr .unit))] at hc
      cases hc
      exact ((bits _ _ ht).step (a := ⟨.inr .fork, PUnit.unit⟩) (b := .inr .unit)
        (h' := h) rfl bh rfl).2
    · rw [St.tree_addThr_of_ne eq] at hc
      exact bits.sync bh ht (.inl a) _ _ hc
  | @join i a _ _ ht _ =>
    refine ⟨fun j c hc => ?_, bh⟩
    by_cases eq : j = .inl a
    · subst j
      rw [St.tree_dropThr_self] at hc
      contradiction
    · rw [St.tree_dropThr_of_ne eq] at hc
      exact bits.sync bh ht .unit _ _ hc
  | detach ht _ =>
    refine ⟨fun j c hc => ?_, bh⟩
    rw [St.tree_detach] at hc
    exact bits.sync bh ht .unit _ _ hc
  | newlock ht _ _ => exact ⟨bits.sync bh ht _, bh⟩
  | acquire ht _ | release ht _ | destroy ht _ => exact ⟨bits.sync bh ht .unit, bh⟩

private theorem bit_init (g : Store) : AllBits g.dom (St.init locking) ∧ Bounded g.dom g := by
  refine ⟨fun i c hc => ?_, subset_rfl, fun a v ha hv => ?_⟩
  · have hi := St.mem_threads.mpr ⟨_, hc⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst i
    have hs : HasSupp locking :=
      ⟨_, SSA.Tree.forget_supports ((SSA.Std.prog2 (𝔸 := Nat)).supports_den PUnit.unit)⟩
    rw [St.tree_init_main hs] at hc
    cases hc
    exact bit_locking
  · exact (ha ((g.hdom a).mpr (by simp [hv]))).elim

private theorem bit_reaches (run : I.M.PoolReaches σ h σ' h')
    (init : AllBits frame σ ∧ Bounded frame h) : AllBits frame σ' ∧ Bounded frame h' := by
  induction run with
  | refl => exact init
  | step st _ ih => exact ih (init.1.preserve init.2 st)

private theorem BitCode.outside {c} (ok : BitCode frame c) {a : Actions.Act} {κ : Actions.R a → Code Value}
    (eq : c = SSA.Tree.node a κ) : Outside frame a := by
  cases ok with
  | ret _ => exact (SSA.Tree.ret_ne_node _ _ _ eq).elim
  | node outside _ _ => exact SSA.Tree.node_act_inj eq ▸ outside

theorem locking_read {a : Nat} {κ : Value → Code Value}
    (run : I.M.PoolReaches (St.init locking) h σ h')
    (read : σ.tree i = some (SSA.Tree.node ⟨.inl (.inl .read), a⟩ κ)) :
    h'.val a = some (.num 0) ∨ h'.val a = some (.num 1) := by
  obtain ⟨bits, bh⟩ := bit_reaches run (bit_init h)
  have ha : a ∉ h.dom := (bits i _ read).outside rfl
  cases eq : h'.val a with
  | none =>
    have bad : I.M.PoolFault σ h' := .base read (by
      change (h'.val a).map _ = none
      rw [eq]
      rfl)
    exact ((SSA.Std.prog2_runs h).1 (Machine.faults_of_poolFaults
      (Machine.withGhost_equivariant SSA.Std.equivariant) ⟨_, _, run, bad⟩)).elim
  | some v =>
    rcases bh.bits a v ha eq with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

private theorem BitCode.returns {c} {v : Value} (ok : BitCode frame c) (eq : c = SSA.Tree.ret v) :
    Bit v := by
  cases ok with
  | ret hv => exact SSA.Tree.ret_inj eq ▸ hv
  | node _ _ _ => exact (SSA.Tree.ret_ne_node _ _ _ eq.symm).elim

private theorem bit_exit {v : Value} (ex : I.M.PoolExits σ h B v h')
    (init : AllBits frame σ ∧ Bounded frame h) : Bit v := by
  induction ex with
  | done hd => exact (init.1 _ _ (St.done_iff.mp hd).1).returns rfl
  | step st _ ih => exact ih (init.1.preserve init.2 st)

theorem prog2_returns {v : Value} (ex : I.M.withSched.Exits (SSA.Std.run2 (𝔸 := Nat)) h B v h') :
    v = .num 0 ∨ v = .num 1 := by
  obtain ⟨_, v', _, run, eq⟩ := Machine.poolExits_of_exits
    (Machine.withGhost_equivariant SSA.Std.equivariant) ex
  have hv := bit_exit run (bit_init h)
  obtain ⟨π, perm, _⟩ := Res.mk_eq_mk.mp eq
  have val : π • v = v' := congrArg Prod.fst perm
  rcases hv with rfl | rfl <;> cases v <;> simp_all [Val.smul_num, Val.smul_name]

theorem locking_values (b : Base) (p : Option RacePolicy) (v : Value) :
    (∃ es σ h' s, Schedule (fun _ => false) (St.init locking) SSA.Heap.empty es σ h' ∧
      b.observe p (start SSA.Heap.empty) es s ∧ s.control.done ∧ σ.Done v) ↔
        v = .num 0 ∨ v = .num 1 := by
  constructor
  · rintro ⟨_, _, _, _, log, obs, _, done⟩
    exact prog2_returns ((locking_post log obs).exits v done)
  · have get (first : Bool) :
        ∃ es σ h' s, Schedule (fun _ => false) (St.init locking) SSA.Heap.empty es σ h' ∧
          b.observe p (start SSA.Heap.empty) es s ∧ s.control.done ∧ σ.Done (.num first.toNat) := by
      obtain ⟨_, _, _, _, _, log, done, ended, all, _⟩ := locking_runs first
      exact ⟨_, _, _, _, log, all b p, ended, done⟩
    rintro (rfl | rfl)
    · exact get false
    · exact get true

end
end Silmaril.Proofs.SSA.MemoryDialects.Typed.Examples
