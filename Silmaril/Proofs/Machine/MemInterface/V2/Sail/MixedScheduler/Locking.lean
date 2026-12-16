module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.LockProtocol
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Contracts
public import Silmaril.SSA.MemoryDialects.Typed.Examples.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open Silmaril.Memory.Execution (append)
open SSA.RAModelBridge (Step Run Exits)

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects.Typed (Code Value T I Actions continuation)
open Silmaril.SSA.MemoryDialects.Typed.Examples (locking)

noncomputable section
private abbrev Sched := SSA.RAModelBridge.Scheduler Nat Value

/- The denotation and tree-update arguments adapt the public repository's
MemoryDialects.Typed.Examples proof for Neel Krishnaswami's Std.prog2.
The turns, physical addresses, permissions and replay below are specific to Sail. -/
private def stop : Code Value :=
  SSA.Tree.node ⟨.inr .stop, PUnit.unit⟩ fun b => PEmpty.elim b

private def cleanup (a : Nat) (v : Value) : Code Value :=
  SSA.Tree.node ⟨.inl (.inl .free), a⟩ fun _ => SSA.Tree.ret v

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

private theorem resume {σ : Sched} {i : Thr Nat} {a : Actions.Act}
    {κ : Actions.R a → Code Value} (ht : σ.tree i = some (SSA.Tree.node a κ)) (b : Actions.R a) :
    (σ.setTree i (κ b)).tree i = some (κ b) :=
  St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (continuation ht b)

private theorem done {σ : Sched} {v : Value}
    (main : σ.tree Thr.main = some (SSA.Tree.ret v)) (alone : σ.thr.dom = ∅) : σ.Done v := by
  refine ⟨Option.some.inj main, fun a _ ha => ?_⟩
  have hm := (σ.thr.hdom a).mpr (by rw [ha]; exact Option.some_ne_none _)
  simp [alone] at hm

private structure LockPair (σ : Sched) (l j : Nat) (ls : LockSt) (m c : Code Value) : Prop where
  main : σ.tree Thr.main = some m
  child : σ.tree (.inl j) = some c
  dom : σ.thr.dom = {j}
  mode : σ.mode j = some .joinable
  lock : σ.lk.val l = some ls

variable {σ : SSA.RAModelBridge.Scheduler Nat Value} {l j a : Nat} {ls : LockSt} {m c : Code Value}
  {k : Actions.Act} {κ : Actions.R k → Code Value}

private theorem distinct (j : Nat) : Thr.main ≠ Sum.inl j := fun bad => nomatch bad

private theorem LockPair.mainStep (ok : LockPair σ l j ls (SSA.Tree.node k κ) c) (r : Actions.R k) :
    LockPair (σ.setTree Thr.main (κ r)) l j ls (κ r) c :=
  ⟨resume ok.main r, by rw [St.tree_setTree_of_ne (distinct j).symm, ok.child],
    by rw [St.thr_dom_setTree, ok.dom], by rw [St.mode_setTree, ok.mode],
    by rw [St.lk_setTree, ok.lock]⟩

private theorem LockPair.childStep (ok : LockPair σ l j ls m (SSA.Tree.node k κ)) (r : Actions.R k) :
    LockPair (σ.setTree (.inl j) (κ r)) l j ls m (κ r) :=
  ⟨by rw [St.tree_setTree_of_ne (distinct j), ok.main], resume ok.child r,
    by rw [St.thr_dom_setTree, ok.dom], by rw [St.mode_setTree, ok.mode],
    by rw [St.lk_setTree, ok.lock]⟩

private theorem LockPair.set (ok : LockPair σ l j ls m c) (st : LockSt) :
    LockPair (σ.setLock l st) l j st m c :=
  ⟨ok.main, ok.child, ok.dom, ok.mode, by rw [St.lk_setLock, FMap.val_insert_self]⟩

private def joining (a l j v : Nat) : Code Value :=
  SSA.Tree.node ⟨.inr .join, j⟩ fun _ =>
    SSA.Tree.node ⟨.inr .destroy, l⟩ fun _ => cleanup a (.num v)

private theorem allocate :
    ∃ c : Source Value, Step 0 lockStart {1} c ∧ SchedulerRA.agrees zeroByte c.mem.heap ∧
      c.pool.tree Thr.main = some (mutex 1) ∧ c.pool.thr.dom = ∅ := by
  have hs : Supports (↑(∅ : Finset Nat) : Set Nat) locking := by
    have h := SSA.Tree.forget_supports ((SSA.Std.prog2 (𝔸 := Nat)).supports_den PUnit.unit)
    simpa [locking, Std.supp_punit] using h
  have atMain := St.tree_init_main (⟨_, hs⟩ : HasSupp locking)
  have small : supp (𝔸 := Nat) (St.init locking) ⊆ ∅ := by
    apply supp_subset
    refine St.supports_of ?_ ?_ (by simp [St.init, FMap.empty]) (by simp [St.init, FMap.empty])
    · rw [Option.some.inj atMain]; exact hs
    · simp [St.init, FMap.empty]
  have h := atMain.trans (congrArg some locking_shape)
  let c : Source Value := ⟨lockStart.pool.setTree Thr.main (mutex 1),
    lockStart.mem.alloc 0 1 (.num 0), lockStart.known ∪ {1}⟩
  refine ⟨c, ⟨.base h (.alloc ?_ (by simp [Val.supp_num]) rfl) ?_, ?_, rfl⟩, ?_, resume h (1 : Nat), ?_⟩
  · change 1 ∉ supp (SSA.SepAlg.emp : SSA.Heap Nat)
    simp [SSA.NomSepAlg.supp_emp]
  · exact Finset.disjoint_singleton_left.mpr fun hm => by simpa using small hm
  · change Disjoint {1} (insert 0 (supp (SSA.SepAlg.emp : SSA.Heap Nat)))
    simp [SSA.NomSepAlg.supp_emp]
  · intro x
    change ((SSA.Heap.empty : SSA.Heap Nat).set 1 (.num 0)).val x = _
    by_cases h : x = 1 <;> simp [SSA.Heap.set_val, SSA.Heap.empty, zeroByte, SchedulerRA.single,
      SchedulerRA.value, h]
  · change ((St.init locking).setTree Thr.main _).thr.dom = ∅
    simp [St.thr_dom_setTree, St.thr_init, FMap.empty]

variable {N : Finset Nat}

private theorem LockPair.read (ok : LockPair σ l j .free (locked 1 l (.inl j)) c) (b : Byte) :
    ∃ τ, Execution (Issue 0) ⟨σ, N⟩ (critical l (.load 0 1 [b])) ⟨τ, N⟩ ∧
      LockPair τ l j .free (joining 1 l j b.toNat) c := by
  unfold locked at ok
  have x := (ok.mainStep PUnit.unit).set .held
  have y := x.mainStep (SchedulerRA.value b)
  unfold afterRead at y
  have z := (y.mainStep PUnit.unit).set .free
  refine ⟨_, ?_, z⟩
  exact .cons (.acquire (i := Thr.main) ok.main ok.lock)
    (.cons (.mem (.read (i := Thr.main) x.main))
      (.cons (.release (i := Thr.main) y.main y.lock) (.nil _)))

private theorem LockPair.write (ok : LockPair σ l j .free m (locked 1 l (.inr .unit))) :
    ∃ τ, Execution (Issue 0) ⟨σ, N⟩ (critical l (.store j 1 [1])) ⟨τ, N⟩ ∧
      LockPair τ l j .free m stop := by
  unfold locked at ok
  have x := (ok.childStep PUnit.unit).set .held
  have y := x.childStep PUnit.unit
  have z := (y.childStep PUnit.unit).set .free
  refine ⟨_, ?_, z⟩
  exact .cons (.acquire (i := .inl j) ok.child ok.lock)
    (.cons (.mem (.write (i := .inl j) (b := 1) x.child))
      (.cons (.release (i := .inl j) y.child y.lock) (.nil _)))

private theorem LockPair.middle (ok : LockPair σ l j .free (locked 1 l (.inl j)) (locked 1 l (.inr .unit)))
    (first : Bool) :
    ∃ τ, Execution (Issue 0) ⟨σ, N⟩ (sections l j first) ⟨τ, N⟩ ∧
      LockPair τ l j .free (joining 1 l j first.toNat) stop := by
  cases first
  · obtain ⟨_, r, mid⟩ := ok.read (N := N) 0
    obtain ⟨_, w, out⟩ := mid.write (N := N)
    exact ⟨_, append r w, out⟩
  · obtain ⟨_, w, mid⟩ := ok.write (N := N)
    obtain ⟨_, r, out⟩ := mid.read (N := N) 1
    exact ⟨_, append w r, out⟩

private theorem LockPair.finish (v : Nat) (ok : LockPair σ l j .free (joining 1 l j v) stop) :
    ∃ q r, Execution (Issue 0) ⟨σ, N⟩ [.sync j .finish, .sync 0 (.join j)] q ∧
      Local 0 q 0 r ∧ r.pool.tree Thr.main = some (cleanup 1 (.num v)) ∧ r.pool.thr.dom = ∅ := by
  have ready := St.joinReady_iff.mpr ⟨ok.mode, stop, ok.child, ended_stop _⟩
  let d : Code Value := SSA.Tree.node ⟨.inr .destroy, l⟩ fun _ => cleanup 1 (.num v)
  let σ₁ := (σ.setTree Thr.main d).dropThr j
  let σ₂ := (σ₁.setTree Thr.main (cleanup 1 (.num v))).dropLock l
  unfold joining at ok
  have t₁ : σ₁.tree Thr.main = some d := by
    unfold σ₁
    rw [St.tree_dropThr_of_ne (distinct j)]
    exact resume ok.main .unit
  unfold d at t₁
  have free : σ₁.lk.val l = some .free := by simp only [σ₁, St.lk_dropThr, St.lk_setTree, ok.lock]
  refine ⟨⟨σ₁, N⟩, ⟨σ₂, N⟩, ?_,
    Local.destroy (root := 0) (q := ⟨σ₁, N⟩) (i := Thr.main) t₁ free, resume t₁ .unit, ?_⟩
  · exact .cons (.finish (i := .inl j) ok.child (ended_stop _))
      (.cons (.join (i := Thr.main) ok.main ready) (.nil _))
  · simp [σ₂, σ₁, St.thr_dom_setTree, St.thr_dropLock, St.thr_dom_dropThr, ok.dom]

private theorem mixed (c : Source Value) (first : Bool)
    (t₁ : c.pool.tree Thr.main = some (mutex 1)) (alone : c.pool.thr.dom = ∅) :
    ∃ l j r, Runs .sc 0 ((site c, deposit l), parent) r zeroByte (word l j first) oneByte ∧
      r.2.status j = .joined ∧ r.1.1.pool.tree Thr.main = some (cleanup 1 (.num first.toNat)) ∧
      r.1.1.pool.thr.dom = ∅ := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (α := Nat) (supp c.pool ∪ c.known)
  let f : Code Value := SSA.Tree.node ⟨.inr .fork, PUnit.unit⟩ (locked 1 l)
  let σ₂ := (c.pool.setTree Thr.main f).setLock l .free
  let D := c.known ∪ {l}
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (α := Nat) (insert 0 (supp σ₂ ∪ D))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hl hj
  let σ₃ := (σ₂.setTree Thr.main (locked 1 l (.inl j))).addThr j (locked 1 l (.inr .unit))
  unfold mutex at t₁
  have create : Local 0 (site c) 0 ⟨σ₂, D⟩ := Local.create (root := 0) (q := site c) (i := Thr.main) t₁ hl.1 hl.2
  have t₂ : σ₂.tree Thr.main = some f := resume t₁ l
  unfold f at t₂
  have fork : Issue 0 ⟨σ₂, D⟩ (.sync 0 (.spawn j)) ⟨σ₃, D ∪ {j}⟩ :=
    .fork (i := Thr.main) t₂ hj.2.1 hj.2.2
  have pair : LockPair σ₃ l j .free (locked 1 l (.inl j)) (locked 1 l (.inr .unit)) := by
    constructor
    · unfold σ₃
      rw [St.tree_addThr_of_ne (distinct j)]
      exact resume t₂ (.inl j)
    · exact St.tree_addThr_self _ _ (continuation t₂ (.inr .unit))
    · simp [σ₃, σ₂, St.thr_dom_setTree, St.thr_setLock, St.thr_dom_addThr, alone]
    · exact St.mode_addThr_self ..
    · simp only [σ₃, σ₂, St.lk_addThr, St.lk_setTree, St.lk_setLock, FMap.val_insert_self]
  obtain ⟨_, mid, both⟩ := pair.middle (N := D ∪ {j}) first
  obtain ⟨q, z, last, destroy, free, noKids⟩ := both.finish (N := D ∪ {j}) first.toNat
  have ctrl : Execution (Issue 0) ⟨σ₂, D⟩ (word l j first) q := .cons fork (append mid last)
  obtain ⟨y, prot, active, joined⟩ := word_lifecycle l j first hj.1
  let r := ((z, deposit l), y)
  have tail : Scheduled 0 ((q, deposit l), y) [] r :=
    prepend_local destroy active ⟨[], .refl, rfl⟩
  have all := realize ctrl (word_permissions l j first) prot tail
  rw [List.append_nil] at all
  exact ⟨l, j, r, ⟨prepend_local create rfl all, word_bytes l j first⟩, joined, free, noKids⟩

private theorem retire (d : Source Value) (v : Value)
    (bytes : SchedulerRA.agrees oneByte d.mem.heap)
    (here : d.pool.tree Thr.main = some (cleanup 1 v)) (alone : d.pool.thr.dom = ∅) :
    ∃ e, Step 0 d ∅ e ∧ e.mem.heap = SSA.Heap.empty ∧ e.pool.Done v := by
  let e : Source Value := ⟨d.pool.setTree Thr.main (.ret v), d.mem.free 1, d.known⟩
  unfold cleanup at here
  have live : 1 ∈ d.mem.heap.dom := (d.mem.heap.hdom _).mpr (by rw [bytes 1]; exact Option.some_ne_none _)
  refine ⟨e, ⟨.base here (.free live) (Finset.disjoint_empty_left _),
    Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩, ?_,
    done (resume here .unit) (by simp [e, St.thr_dom_setTree, alone])⟩
  apply SSA.Heap.ext_val
  funext x
  change (d.mem.heap.erase 1).val x = none
  by_cases eq : x = 1
  · simp [SSA.Heap.erase, eq]
  · have miss : entryByte 1 [1] x = none :=
      (RA.entry_none ..).mpr (by unfold RA.InSpan; simp; omega)
    simp [SSA.Heap.erase, eq, bytes x, oneByte, writeMem, zeroByte, SchedulerRA.single]
    exact miss

private theorem last {c d e : Source Value} {B : Finset Nat}
    (run : Run 0 c B d) (st : Step 0 d ∅ e) : Run 0 c B e := by
  induction run with
  | refl => exact .step st (.refl _)
  | step s _ ih => exact .step s (ih st)

theorem locking_runs (first : Bool) :
    ∃ k j r B c d e, Step 0 lockStart {1} c ∧ SchedulerRA.agrees zeroByte c.mem.heap ∧
      (∀ b p, Checked b p 0 ((site c, deposit k), parent) r zeroByte (word k j first) oneByte) ∧
      r.2.status j = .joined ∧ Path 0 c (word k j first) B d ∧ site d = r.1.1 ∧
      SchedulerRA.agrees oneByte d.mem.heap ∧ Step 0 d ∅ e ∧ e.mem.heap = SSA.Heap.empty ∧
      Exits 0 lockStart ({1} ∪ B) (.num first.toNat) e ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run lockStart.pool) SSA.Heap.empty
        ({1} ∪ B) (.num first.toNat) SSA.Heap.empty := by
  obtain ⟨c, alloc, zero, start, single⟩ := allocate
  obtain ⟨k, j, r, sc, joined, free, alone⟩ := mixed c first start single
  have total := SSA.RAModelBridge.lock_total 0 (SSA.Heap.empty : SSA.Heap Nat)
  have cert := SSA.RAModelBridge.run_certified total.certified (.step alloc (.refl c))
  obtain ⟨_, _, _, _, _, _, _, reserved⟩ := cert.2
  have safe : ¬ SSA.RAModelBridge.Faults 0 c := by
    rintro ⟨_, _, run, bad⟩
    exact total.safe ⟨_, _, .step alloc run, bad⟩
  obtain ⟨B, d, path, run, _, siteEq, one⟩ := runs sc rfl cert.1 reserved zero (.inr safe)
  rw [← siteEq] at free alone
  obtain ⟨e, st, empty, done⟩ := retire d _ one free alone
  have ex : Exits 0 lockStart ({1} ∪ B) (.num first.toNat) e := ⟨.step alloc (last run st), done⟩
  have pin := SSA.RAModelBridge.exits_project total.certified ex
  rw [empty] at pin
  exact ⟨k, j, r, B, c, d, e, alloc, zero, fun _ _ => checked_iff.mpr sc, joined,
    path, siteEq, one, st, empty, ex, pin⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
