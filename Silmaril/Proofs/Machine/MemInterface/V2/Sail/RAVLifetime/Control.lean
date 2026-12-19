module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Program
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Reflection

/-! The erased designated tree of Neel Krishnaswami’s example and its private-worker prefix.
The nonacting thread is either absent, waiting for a live child, or already stopped. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
open _root_.SSA (St Thr Val Tree)
open _root_.SSA.Nom _root_.SSA.RAGhostFree
open _root_.SSA.Designated (ETm)
open _root_.SSA.Designated.Ref (CTm)
open _root_.SSA.Designated.SC.Std (thr prog1 child1 val_var_z val_numT val_var_s)

private abbrev T := Code (Val Nat)

private def stop : T := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim
private def retire (a : Nat) : T := SSA.Tree.node ⟨.inl .free, a⟩ fun _ => stop
private def startChild : T := SSA.Tree.node ⟨.inl .alloc, Val.num 2⟩ retire
private def exitByte (b : Nat) (v : Val Nat) : T := SSA.Tree.node ⟨.inl .free, b⟩ fun _ => .ret v
private def load (b : Nat) : T := SSA.Tree.node ⟨.inl .read, b⟩ (exitByte b)
private def store (b : Nat) : T := SSA.Tree.node ⟨.inl .write, (b, Val.num 1)⟩ fun _ => stop
private def waitFor (p : T) (i : Nat) : T := SSA.Tree.node ⟨.inr .join, i⟩ fun _ => p
private def fork (p q : T) : T := SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim (waitFor p) fun _ => q)
private def handoff : T := SSA.Tree.node ⟨.inl .alloc, Val.num 0⟩ fun b => fork (load b) (store b)

private theorem stop_shape : (SSA.Tree.stop₀ : T) = stop := by
  unfold SSA.Tree.stop₀ stop
  erw [SSA.Tree.thrOp₀_bind]

private theorem shape : program.erased.den₀ (thr Nat) PUnit.unit = fork handoff startChild := by
  dsimp only [program, child, CTm.erased, ETm.den₀]
  simp only [SSA.Tree.bind_node, SSA.Tree.ret_bind]
  erw [SSA.Tree.thrOp₀_bind]
  refine congrArg (SSA.Tree.node _) ?_
  funext r
  cases r with
  | inr _ =>
    dsimp only [Sum.elim_inr, startChild]
    erw [val_numT, stop_shape]
    refine congrArg (SSA.Tree.node _) ?_
    funext a
    erw [val_var_z]
    rfl
  | inl i =>
    dsimp only [Sum.elim_inl, waitFor]
    erw [SSA.Tree.thrOp₀_bind, val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    dsimp only [prog1, child1, CTm.wk, CTm.ren, CTm.erased, ETm.den₀]
    simp only [SSA.Tree.bind_node, SSA.Tree.ret_bind]
    dsimp only [SSA.Tm.ren, SSA.MRen.liftC, SSA.Ren.lift]
    erw [val_numT]
    refine congrArg (SSA.Tree.node _) ?_
    funext b
    erw [SSA.Tree.thrOp₀_bind]
    refine congrArg (SSA.Tree.node _) ?_
    funext x
    cases x with
    | inr _ =>
      dsimp only [Sum.elim_inr, store]
      erw [SSA.Designated.SC.Std.val_pair, val_var_z, val_numT, stop_shape]
    | inl j =>
      dsimp only [Sum.elim_inl, waitFor]
      erw [SSA.Tree.thrOp₀_bind, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext w
      erw [val_var_s, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext v
      erw [val_var_s, val_var_s, val_var_z]
      refine congrArg (SSA.Tree.node _) ?_
      funext y
      erw [val_var_s, val_var_z]

private abbrev S := Pool (Val Nat)
private abbrev A := SSA.thrSig Nat Sig

variable {σ : Pool (Val Nat)} {t : Thr Nat} {k : (SSA.thrSig Nat Sig).Kind} {v : (SSA.thrSig Nat Sig).Arg k}
  {κ : (SSA.thrSig Nat Sig).Ret k → Code (Val Nat)} {r : (SSA.thrSig Nat Sig).Ret k} {D : Finset Nat}

private theorem cont (node : σ.tree t = some (SSA.Tree.node (R := A.R) (⟨k, v⟩ : A.Act) κ)) (y : A.Ret k) :
    SSA.HasSupp (𝔸 := Nat) (S := Sig) (X := Val Nat) (κ y) :=
  ⟨_, SSA.Tree.supports_node_sub (St.supports_tree (supp_supports σ) node) y⟩

private theorem resume (node : σ.tree t = some (SSA.Tree.node (R := A.R) (⟨k, v⟩ : A.Act) κ)) (y : A.Ret k) :
    (σ.setTree t (κ y)).tree t = some (κ y) :=
  St.tree_setTree_self (St.mem_threads.2 ⟨_, node⟩) (cont node y)

private theorem advance (node : σ.tree t = some (SSA.Tree.node (R := A.R) (⟨k, v⟩ : A.Act) κ))
    (h : Supports (↑D : Set Nat) σ) (ht : Supports (↑D : Set Nat) t)
    (hr : Supports (↑D : Set Nat) r) : Supports (↑D : Set Nat) (σ.setTree t (κ r) : S) := by
  intro π hp
  rw [St.smul_setTree, h π hp, ht π hp,
    SSA.Tree.supports_sub_of_supports (St.supports_tree h node) (Finset.Subset.refl D) hr π hp]

private theorem launch {p q : T} {i : Nat}
    (node : σ.tree Thr.main = some (fork p q)) (h : Supports (↑D : Set Nat) σ) (hi : i ∈ D) :
    Supports (↑D : Set Nat) ((σ.setTree Thr.main (waitFor p i)).addThr i q : S) := by
  have hl : Supports (↑D : Set Nat) (Sum.inl i : Thr Nat) := fun π hp => congrArg Sum.inl (hp i hi)
  have hr : Supports (↑D : Set Nat) (Thr.main : Thr Nat) := fun _ _ => rfl
  have m := advance node h hr hl
  have c := SSA.Tree.supports_sub_of_supports (St.supports_tree h node) (Finset.Subset.refl D) hr
  intro π hp
  rw [St.smul_addThr, hp i hi, show π • q = q from c π hp,
    show π • σ.setTree Thr.main (waitFor p i) = _ from m π hp]
  rfl

private theorem start : (target program).tree Thr.main = some (fork handoff startChild) ∧
    Supports (↑(∅ : Finset Nat) : Set Nat) (target program) := by
  have h := ETm.supports_den₀ (T := thr Nat) program.erased PUnit.unit
  have hs : Supports (↑(∅ : Finset Nat) : Set Nat) (program.erased.den₀ (thr Nat) PUnit.unit) := by
    erw [SSA.supp_unit] at h
    exact h
  have here := St.tree_init_main ⟨_, hs⟩
  refine ⟨here.trans (congrArg some shape), St.supports_of ?_ ?_ (by rfl) (by rfl)⟩
  · exact Option.some.inj here ▸ hs
  · intro _ _ e; cases e

open Silmaril.X86.MemoryModel.Tso (Execution Byte)
open LifetimeOwnership
open SchedulerRA (value)

private theorem active {i : Nat} {p : T} {f : Sig.Kind} {arg : Sig.Arg f} {k : Sig.Ret f → T}
    (ids : σ.thr.dom = {i}) (hi : i ≠ 0) (mode : σ.mode i = some .joinable)
    (parent : σ.tree Thr.main = some (waitFor p i))
    (worker : σ.tree (slot i) = some (SSA.Tree.node (R := A.R) ⟨.inl f, arg⟩ k)) : Only σ i := by
  have sid : slot i = .inl i := ite_eq_right hi
  exact waiting ids hi (St.joinWait_iff.2 ⟨mode, _, sid ▸ worker, SSA.not_ended_base f arg k⟩) parent

private theorem first {q : S} (node : q.tree Thr.main = some (fork handoff startChild))
    (h : Supports (↑(∅ : Finset Nat) : Set Nat) q) (empty : q.thr.dom = ∅)
    (c : Cell) (i : Nat) (hi : i ≠ 0) (ha : c.addr ≠ i) :
    ∃ z, Execution Serial q (Workers.first c i) z ∧
      z.tree Thr.main = some handoff ∧ z.thr.dom = ∅ ∧
      Supports (↑({i, c.addr} : Finset Nat) : Set Nat) z := by
  let u := (q.setTree Thr.main (waitFor handoff i)).addThr i startChild
  let v := u.setTree (slot i) (retire c.addr)
  let w := v.setTree (slot i) stop
  let z := (w.setTree Thr.main handoff).dropThr i
  have sid : slot i = .inl i := ite_eq_right hi
  have other : Thr.main ≠ .inl i := fun e => nomatch e
  have spawn : Request q (.sync 0 (.spawn i)) u :=
    .fork (t := 0) node hi (fun hx => Finset.notMem_empty _ (supp_subset h hx))
  have parent : u.tree Thr.main = some (waitFor handoff i) :=
    (St.tree_addThr_of_ne other _).trans (resume node (.inl i))
  have worker : u.tree (slot i) = some startChild := by
    rw [sid]
    exact St.tree_addThr_self _ i (cont node (.inr .unit))
  have su : Supports (↑({i} : Finset Nat) : Set Nat) u := launch node (h.mono (by simp)) (by simp)
  have born : Request u (.alloc i c 2) v :=
    .alloc worker (fun hx => ha (Finset.mem_singleton.mp (supp_subset su hx)))
  have made : v.tree (slot i) = some (retire c.addr) := resume worker c.addr
  have free : Request v (.free i c) w := .free made
  have done : w.tree (slot i) = some stop := resume made .unit
  have ne : Thr.main ≠ slot i := by rw [sid]; exact other
  have pending : w.tree Thr.main = some (waitFor handoff i) :=
    (St.tree_setTree_of_ne ne _).trans ((St.tree_setTree_of_ne ne _).trans parent)
  have mode : w.mode i = some .joinable :=
    (St.mode_setTree ..).trans ((St.mode_setTree ..).trans (St.mode_addThr_self ..))
  have ack : Request w (.sync i .finish) w := .finish done (.inr ⟨_, rfl⟩)
  have ready : w.JoinReady i := St.joinReady_iff.mpr ⟨mode, _, sid ▸ done, .inr ⟨_, rfl⟩⟩
  have join : Request w (.sync 0 (.join i)) z := .join (t := 0) pending ready
  have here : z.tree Thr.main = some handoff := (St.tree_dropThr_of_ne other).trans (resume pending .unit)
  have udom : u.thr.dom = {i} := by simp [u, St.thr_dom_addThr, St.thr_dom_setTree, empty]
  have vdom : v.thr.dom = {i} := (St.thr_dom_setTree ..).trans udom
  have wdom : w.thr.dom = {i} := (St.thr_dom_setTree ..).trans vdom
  have ou := active udom hi (St.mode_addThr_self ..) parent worker
  have ov := active vdom hi ((St.mode_setTree ..).trans (St.mode_addThr_self ..))
    ((St.tree_setTree_of_ne ne _).trans parent) made
  refine ⟨z, .cons ⟨spawn, alone empty⟩ (.cons ⟨born, ou⟩ (.cons ⟨free, ov⟩
    (.cons ⟨ack, trivial⟩ (.cons ⟨join, ready_main wdom ready⟩ (.nil _))))), here, ?_, ?_⟩
  · simp [z, w, v, u, St.thr_dom_setTree, St.thr_dom_dropThr, St.thr_dom_addThr, empty]
  · let D : Finset Nat := {i, c.addr}
    have si : Supports (↑D : Set Nat) (slot i) := by
      rw [sid]; exact fun π hp => congrArg Sum.inl (hp i (by simp [D]))
    have sv : Supports (↑D : Set Nat) v :=
      advance (k := .inl .alloc) (D := D) (r := c.addr) worker (su.mono (by simp [D])) si
        (fun _ hp => hp c.addr (by simp [D]))
    have sw : Supports (↑D : Set Nat) w :=
      advance (σ := v) (t := slot i) (κ := fun _ => stop) (k := .inl .free) (r := .unit)
        made sv si (fun _ _ => rfl)
    have sj := advance (σ := w) (t := Thr.main) (κ := fun _ => handoff) (k := .inr .join) (r := PUnit.unit)
      pending sw (fun _ _ => rfl) (fun _ _ => rfl)
    intro π hp
    unfold z
    rw [St.smul_dropThr, hp i (by simp), show π • w.setTree Thr.main handoff = _ from sj π hp]

private theorem second (c : Cell) (j : Nat) (d : Byte)
    (node : σ.tree Thr.main = some handoff) (empty : σ.thr.dom = ∅) (h : Supports (↑D : Set Nat) σ)
    (hb : c.addr ∉ D) (hj : j ≠ 0) (fresh : j ∉ insert c.addr D) :
    ∃ z, Execution Serial σ (transfer c j d) z ∧ z.Done (value d) := by
  let b := c.addr
  let m := σ.setTree Thr.main (fork (load b) (store b))
  let u := (m.setTree Thr.main (waitFor (load b) j)).addThr j (store b)
  let w := u.setTree (slot j) stop
  let x := (w.setTree Thr.main (load b)).dropThr j
  let y := x.setTree Thr.main (exitByte b (value d))
  let z := y.setTree Thr.main (.ret (value d))
  have sid : slot j = .inl j := ite_eq_right hj
  have other : Thr.main ≠ .inl j := fun e => nomatch e
  have born : Request σ (.alloc 0 c 0) m := .alloc (t := 0) (b := 0) node (fun hx => hb (supp_subset h hx))
  have made : m.tree Thr.main = some (fork (load b) (store b)) := resume node b
  have sm : Supports (↑(insert b D) : Set Nat) m :=
    advance (k := .inl .alloc) (D := insert b D) (r := b) node (h.mono (by simp))
      (fun _ _ => rfl) (fun _ hp => hp b (by simp))
  have spawn : Request m (.sync 0 (.spawn j)) u :=
    .fork (t := 0) made hj (fun hx => fresh (supp_subset sm hx))
  have worker : u.tree (slot j) = some (store b) := by
    rw [sid]
    exact St.tree_addThr_self _ j (cont made (.inr .unit))
  have write : Request u (.write j c 1) w := .write (b := 1) (c := c) (t := j) worker
  have done : w.tree (slot j) = some stop := resume worker .unit
  have ne : Thr.main ≠ slot j := by rw [sid]; exact other
  have pending : w.tree Thr.main = some (waitFor (load b) j) :=
    (St.tree_setTree_of_ne ne _).trans ((St.tree_addThr_of_ne other _).trans (resume made (.inl j)))
  have mode : w.mode j = some .joinable := (St.mode_setTree ..).trans (St.mode_addThr_self ..)
  have ack : Request w (.sync j .finish) w := .finish done (.inr ⟨_, rfl⟩)
  have ready : w.JoinReady j := St.joinReady_iff.mpr ⟨mode, _, sid ▸ done, .inr ⟨_, rfl⟩⟩
  have join : Request w (.sync 0 (.join j)) x := .join (t := 0) pending ready
  have next : x.tree Thr.main = some (load b) := (St.tree_dropThr_of_ne other).trans (resume pending .unit)
  have rd : Request x (.read 0 c d) y := .read (t := 0) (b := d) (c := c) next
  have got : y.tree Thr.main = some (exitByte b (value d)) := resume next (value d)
  have del : Request y (.free 0 c) z := .free (t := 0) (c := c) got
  have here : z.tree Thr.main = some (.ret (value d)) := resume got .unit
  have ret : Request z (.sync 0 .finish) z := .finish (t := 0) here (.inl ⟨_, rfl⟩)
  have mdom : m.thr.dom = ∅ := (St.thr_dom_setTree ..).trans empty
  have udom : u.thr.dom = {j} := by simp [u, St.thr_dom_addThr, St.thr_dom_setTree, mdom]
  have wdom : w.thr.dom = {j} := (St.thr_dom_setTree ..).trans udom
  have xdom : x.thr.dom = ∅ := by simp [x, St.thr_dom_dropThr, St.thr_dom_setTree, wdom]
  have ydom : y.thr.dom = ∅ := (St.thr_dom_setTree ..).trans xdom
  have ou := active udom hj (St.mode_addThr_self ..)
    ((St.tree_addThr_of_ne other _).trans (resume made (.inl j))) worker
  refine ⟨z, .cons ⟨born, alone empty⟩ (.cons ⟨spawn, alone mdom⟩ (.cons ⟨write, ou⟩
    (.cons ⟨ack, trivial⟩ (.cons ⟨join, ready_main wdom ready⟩ (.cons ⟨rd, alone xdom⟩
    (.cons ⟨del, alone ydom⟩ (.cons ⟨ret, trivial⟩ (.nil _)))))))), St.done_iff.mpr ⟨here, ?_⟩⟩
  have none : z.thr.dom = ∅ := (St.thr_dom_setTree ..).trans ydom
  intro t p hp
  cases t with
  | inl i =>
    have mem := St.mem_threads.mpr ⟨_, hp⟩
    dsimp only [St.threads] at mem
    simp [none] at mem
  | inr u =>
    cases u
    exact .inl ⟨_, Option.some.inj (hp.symm.trans here)⟩

theorem script {s : Data} {a b n i j : Nat} (h : Names s a b i j) (d : Byte) :
    ∃ z, Execution Serial (target program) (word a b n i j d) z ∧ z.Done (value d) := by
  have hd := h.distinct
  have hz := h.root
  simp at hd hz
  have hi : i ≠ 0 := by grind
  have ai : a ≠ i := by grind
  have hj : j ≠ 0 := by grind
  have hb : b ∉ ({i, a} : Finset Nat) := by simp; grind
  have fresh : j ∉ ({b, i, a} : Finset Nat) := by simp; grind
  obtain ⟨σ, pre, node, empty, sup⟩ := first start.1 start.2 rfl ⟨a, n⟩ i hi ai
  obtain ⟨z, post, done⟩ := second ⟨b, n + 1⟩ j d node empty sup hb hj fresh
  exact ⟨z, pre.append post, done⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
