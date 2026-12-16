module

public import Silmaril.Proofs.SSA.RAModelBridge.Observations
public import Silmaril.SSA.Krishnaswami.Std.Example.Thms
public import Silmaril.SSA.Krishnaswami.Std.ExampleLock.Thms

public section

/-! Krishnaswami's two closed programs, a stale read and a reachable use-after-free. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg Ref
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

theorem fork_join_total (root : A) (g : Heap A) :
    Total root (start root (Std.prog1.den PUnit.unit) g) g (Machine.plus (exitPostT Std.post1)) :=
  typed_total (Std.prog1_der (Ax := fun _ _ _ _ => False) .tot) (initial_wf g)
    (join_comm (join_emp g)) initial_visible ⟨rfl, rfl⟩

theorem fork_join_value (root : A) (g : Heap A) :
    (∃ B d, Exits root (start root (Std.prog1.den PUnit.unit) g) B (Val.num 1) d) ∧
      ∀ B x d, Exits root (start root (Std.prog1.den PUnit.unit) g) B x d → x = Val.num 1 := by
  have h := fork_join_total root g
  have value : ∀ B x d, Exits root (start root (Std.prog1.den PUnit.unit) g) B x d → x = Val.num 1 := by
    intro B x d he
    obtain ⟨B₁, v, _, _, e, _, _, _, p, _, hp, _⟩ := h.post B x d he
    have hv : v = Val.num 1 := by
      have hnum : p ∈ (Std.isNum (.var .z) 1).sat ((PUnit.unit, v) : (Std.model A).env [Ty.base Std.SBase.val]) :=
        hp.1
      rw [Std.mem_isNum, val_var_z] at hnum
      exact hnum.1
    obtain ⟨π, hπ, _⟩ := Res.mk_eq_mk.mp e
    have hv' : π • x = Val.num 1 := (congrArg Prod.fst hπ).trans hv
    cases x with
    | num _ => exact hv'
    | name _ => cases hv'
  obtain ⟨B, x, d, he⟩ := h.completion _ _ (.refl _)
  exact ⟨⟨B, d, value B x d he ▸ he⟩, value⟩

theorem lock_total (root : A) (g : Heap A) :
    Total root (start root (Std.prog2.den PUnit.unit) g) g (Machine.plus (exitPostT Std.post2)) :=
  typed_total (Std.prog2_der (Ax := fun _ _ _ _ => False) .tot) (initial_wf g)
    (join_comm (join_emp g)) initial_visible ⟨rfl, rfl⟩

/-- Even a well-formed history can return a superseded value to a different thread. -/
theorem stale_read (t u x : A) (hu : u ≠ t) :
    let m := Memory.initial (Heap.single x (.num 0))
    let m' := m.write t x (.num 1) 1
    Access m t (Std.writeA x (.num 1)) ∅ PUnit.unit m' ∧ m'.WF ∧
      (∃ d, Access m' u (Std.readA x) ∅ (Val.num 0) d) ∧
      ¬ ∃ w, (Std.model A).Mt.ActStep (Std.readA x) m'.heap ∅ (Val.num 0) w := by
  let m := Memory.initial (Heap.single x (.num 0))
  let m' := m.write t x (.num 1) 1
  have hs : Access m t (Std.writeA x (.num 1)) ∅ PUnit.unit m' :=
    .write (Finset.mem_singleton_self _) (Nat.zero_lt_succ _) (by
      rw [show m.log x = RA.Hist.empty.add 0 ((m.heap.val x).getD (.num 0), .zero) from rfl,
        RA.Hist.add_msg_ne _ _ (by decide)]
      rfl)
  have hv : m'.heap.val x = some (.num 1) := by simp [m', m, Memory.initial, Memory.write, Heap.set_val]
  refine ⟨hs, access_wf (initial_wf _) hs, ?_, ?_⟩
  · have hu' : (m'.view (.inl u)).ts x ≤ 0 := by simp [m', m, Memory.initial, Memory.write, hu]
    have e : (m'.log x).msg 0 = some (Val.num 0, RA.View.zero) := by
      simp [m', m, Memory.write, Memory.initial, RA.Hist.add_msg_ne, Heap.single_val]
    exact ⟨_, .read (Heap.mem_dom_of_eq_some hv) hu' e⟩
  · rintro ⟨w, O, e, ho, hsub, _⟩
    have hst := (Std.mt_step .read x _).symm.trans e
    obtain ⟨_, he, _⟩ := Std.read_mem hv hst ho hsub
    cases he

private abbrev Datum (A : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSig A (Sig A)).R (Val A)

omit [DecidableEq A] [Infinite A] in
private theorem erased_node {S : ActSig} {F X : Type} (k : S.Kind) (v : S.Arg k)
    (r : S.Ret k → Tree (thrSigF A F S).R X) :
    Tree.forget (Tree.bind (Tree.thrF (Tree.op (⟨k, v⟩ : S.Act))) r) =
      Tree.node (⟨.inl k, v⟩ : (thrSig A S).Act) (fun b => Tree.forget (r b)) := by
  rw [Tree.op, Tree.thrF_node_mk, Tree.bind_node]
  refine (Tree.forget_node (.inl k) v _).trans ?_
  congr 1
  funext b
  exact congrArg Tree.forget ((congrArg (fun c => Tree.bind c r) (Tree.thrF_ret b)).trans (Tree.ret_bind b r))

private theorem erase_op {Γ : Ctx Std.sig} (f : Std.SEOp) (v : Tm Std.sig .pure Γ (Std.sig.esrc f))
    (r : CTm (Std.thr A) (Std.sig.etrg f :: Γ) (.arr (Ty.base Std.SBase.val)) .reg)
    (γ : (Std.model A).env Γ) :
    Tree.forget ((CTm.op f v r).den γ) =
      (Tree.node ⟨.inl (.inl f), (Std.model A).val v γ⟩ fun b =>
        Tree.forget (r.den (γ, b)) : Datum A) := by
  simp only [CTm.den]
  exact erased_node (S := Sig A) (.inl f) _ _

theorem use_after_free_fault (root x : A) (v : Val A) :
    let c := start root ((useAfterFree (A := A)).den (PUnit.unit, x)) (Heap.single x v)
    ∃ d, Step root c ∅ d ∧ Fault root d ∧
      (Std.model A).Mt.PoolStep c.pool c.mem.heap ∅ d.pool d.mem.heap ∧
      (Std.model A).Mt.PoolFault d.pool d.mem.heap := by
  let c := start root ((useAfterFree (A := A)).den (PUnit.unit, x)) (Heap.single x v)
  let r : CTm (Std.thr A) [.unit, Ty.base Std.SBase.loc] (.arr (Ty.base Std.SBase.val)) .reg :=
    .op Std.SEOp.read (.var (.s .z)) (.app .stoup (.var .z))
  let κ : PUnit → Datum A := fun u => Tree.forget (r.den ((PUnit.unit, x), u))
  have h0 : c.pool.tree Thr.main = some (Tree.node ⟨.inl (.inl Std.SEOp.free), x⟩ κ) := by
    have h := (useAfterFree (A := A)).supports_den (PUnit.unit, x)
    unfold c start startAt
    rw [St.tree_init_main ⟨_, Tree.forget_supports h⟩]
    congr 1
    unfold useAfterFree
    rw [erase_op]
    have e := val_var_z (I := Std.model A) (Γ := []) (A := Std.sig.esrc Std.SEOp.free) PUnit.unit x
    rw [e]
    rfl
  let d : Config A (Val A) := ⟨c.pool.setTree Thr.main (κ PUnit.unit), c.mem.free x, c.known ∪ ∅⟩
  have hx : x ∈ c.mem.heap.dom := Finset.mem_singleton_self _
  have hstep : Step root c ∅ d :=
    ⟨.base h0 (.free hx) (Finset.disjoint_empty_left _), Finset.disjoint_empty_left _, rfl⟩
  have h1 : ∃ κ', d.pool.tree Thr.main = some (Tree.node ⟨.inl (.inl Std.SEOp.read), x⟩ κ') := by
    have h := r.supports_den ((PUnit.unit, x), PUnit.unit)
    change ∃ _, (c.pool.setTree Thr.main (κ PUnit.unit)).tree Thr.main = _
    rw [St.tree_setTree_self (St.main_mem_threads _) ⟨_, Tree.forget_supports h⟩]
    unfold r
    rw [erase_op]
    have e : (Std.model A).val (Γ := [.unit, Ty.base Std.SBase.loc]) (.var (.s .z))
        ((PUnit.unit, x), PUnit.unit) = x := by simp only [Model.val, Model.var]
    rw [e]
    exact ⟨_, rfl⟩
  obtain ⟨_, h1⟩ := h1
  have hf : (Std.model A).Mt.PoolFault d.pool d.mem.heap := by
    refine .base h1 ((Std.mt_step .read x _).trans ((Std.step_read _ _).trans ?_))
    have he : d.mem.heap.val x = none := Heap.val_eq_none (Finset.notMem_erase _ _)
    rw [he]; rfl
  exact ⟨d, hstep, .inl hf, move_project (initial_wf _) (fun _ _ _ _ _ _ _ _ => le_rfl) hstep.1, hf⟩

end
end SSA.RAModelBridge.Proofs
