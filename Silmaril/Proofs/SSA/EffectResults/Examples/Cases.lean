module

public import Silmaril.SSA.EffectResults.Examples.Defs
import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms

/-! Countermodels for stronger readings of T5. The proof through erasure
adapts the argument of Silmaril's `ClosedPoolSafety.conflict_two_steps`. -/

public section

namespace SSA.EffectResults.Proofs

open Nom SepAlg Ref SSA.Std Machine ClosedPoolSafety
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem choose_typed (μ : Mode) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (.arr (.sum .unit .unit) .top Fx.one) choose
        (Ref.obsA (thr 𝔸) [] ⊤ ∅) (Fx.nbOnly.both Fx.one)) := by
  unfold choose
  refine CDer.conseq μ (CDer.op μ (f := SEOp.ch) .unit .unit (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_) ?_
  · exact CDer.exit μ (.var .z) (Fx.le_refl _) (fun _ _ _ => Set.mem_univ _)
  · change (Ref.obsA (thr 𝔸) [] ⊤ ∅).Entails ((liftA _ .emp).star _)
    rw [liftA_emp, emp_star]
    exact fun _ => Set.Subset.rfl

private theorem eraseOp {X : Type} (a : (model 𝔸).sig.Act)
    (k : (model 𝔸).sig.R a → (thr 𝔸).Tr X) :
    Tree.forget (Tree.bind (Tree.thrF (Tree.op a)) k) =
      Tree.node (⟨.inl a.kind, a.arg⟩ : (thrSig 𝔸 (model 𝔸).sig).Act) fun b => Tree.forget (k b) := by
  rw [Tree.forget_bind, Tree.forget_thrF, Tree.op, Tree.thr_node, Tree.bind_node]
  congr 1
  apply funext
  intro (b : (model 𝔸).sig.R a)
  rw [Tree.thr_ret, Tree.ret_bind]

theorem choose_exits (w : Heap 𝔸) (b : PUnit ⊕ PUnit) :
    (model 𝔸).M.PoolExits (closedPool (choose (𝔸 := 𝔸))) w ∅ b w := by
  let σ := closedPool (choose (𝔸 := 𝔸))
  have ht := St.tree_init_main ⟨_, Tree.forget_supports ((choose (𝔸 := 𝔸)).supports_den PUnit.unit)⟩
  have he : Tree.forget ((choose (𝔸 := 𝔸)).den PUnit.unit) =
      Tree.node (R := (thrSig 𝔸 (model 𝔸).sig).R) ⟨.inl (.inl SEOp.ch), PUnit.unit⟩
        (fun b => Tree.forget (Tree.ret b : (thr 𝔸).Tr (PUnit ⊕ PUnit))) := by
    simp only [choose, CTm.den, Model.act, actT, Model.val]
    exact eraseOp (𝔸 := 𝔸) ⟨.inl SEOp.ch, PUnit.unit⟩ Tree.ret
  have ha : (model 𝔸).M.ActStep ⟨.inl SEOp.ch, PUnit.unit⟩ w ∅ b w := by
    refine ⟨_, SSA.Std.step_ch PUnit.unit w, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    rcases b with ⟨⟩ | ⟨⟩
    · exact .inl rfl
    · exact .inr rfl
  have hs := PoolStep.base (M := (model 𝔸).M) (ht.trans (congrArg some he)) ha
    (Finset.disjoint_empty_left _)
  have hd : (σ.setTree Thr.main (Tree.ret b)).Done b := by
    refine ⟨?_, fun _ _ h => ?_⟩
    · exact Tree.fs_val (show Supports (↑(supp (𝔸 := 𝔸) b) : Set 𝔸) _ from
        fun π hp => by rw [Tree.smul_ret, supp_supports b π hp])
    · change FMap.empty.val _ = some _ at h
      cases h
  rw [Tree.forget_ret] at hs
  have hen := PoolExits.step hs (.done hd)
  rw [Finset.union_empty] at hen
  exact hen

theorem choose_outcomes (w : Heap 𝔸) :
    Result (choose (𝔸 := 𝔸)) w .nb ∧ ¬ ∃ o, outcomes (choose (𝔸 := 𝔸)) w = some {o} := by
  refine ⟨standard (choose_typed .part) ⟨trivial, trivial⟩ ⟨rfl, rfl⟩ (join_comm (join_emp w)), ?_⟩
  rintro ⟨o, ho⟩
  unfold outcomes Machine.out at ho
  split at ho
  · cases ho
  have hh : ∀ b : PUnit ⊕ PUnit, some (Res.mk ∅ (b, w)) = o := by
    intro b
    apply Set.mem_singleton_iff.mp
    rw [← Option.some.inj ho]
    exact .inl ⟨_, _, _, exits_of_poolExits (choose_exits w b), rfl⟩
  have he := Option.some.inj ((hh (.inl PUnit.unit)).trans (hh (.inr PUnit.unit)).symm)
  obtain ⟨π, hπ, _⟩ := Res.mk_eq_mk.mp he
  have eq : Sum.inl (π • PUnit.unit) = Sum.inr PUnit.unit := congrArg Prod.fst hπ
  cases eq

private theorem forkRoot (p : (thr 𝔸).Fml × (thr 𝔸).Fml)
    (f : ThrKind.Ret 𝔸 .fork → (thr 𝔸).Tr PUnit) :
    ∃ κ, Tree.forget (Tree.bind (Tree.thrOp .fork p) f) = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ := by
  unfold Tree.thrOp Tree.op
  erw [Tree.bind_node]
  exact ⟨_, Tree.forget_node (S := (model 𝔸).sig) (.inr .fork) p _⟩

theorem detach_threads (w : Heap 𝔸) :
    Result (forkDetach (𝔸 := 𝔸)) w .nb ∧
      ¬ NoThreads (model 𝔸).M (closedPool (forkDetach (𝔸 := 𝔸))) w := by
  refine ⟨standard (forkDetach_der (Ax := ax 𝔸) .part).toCDer detachFx_nb
    ⟨rfl, rfl⟩ (join_comm (join_emp w)), ?_⟩
  intro hn
  let σ := closedPool (forkDetach (𝔸 := 𝔸))
  let v := Val.num (𝔸 := 𝔸) 0
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) σ ∪ supp w ∪ supp v)
  simp only [Finset.mem_union, not_or] at hl
  have ha : (model 𝔸).M.ActStep ⟨.inl SEOp.alloc, v⟩ w {l} l (w.set l v) := by
    refine ⟨_, SSA.Std.step_alloc v w, ⟨l, hl.1.2, hl.2, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hl.1.2⟩
    change {l} ⊆ supp (𝔸 := 𝔸) (l, w.set l v)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  let c : CTm (thr 𝔸) [.base SBase.loc] (.arr .unit) .reg :=
    .fork (cellF .z 0) (BodyIn.emp.fml 0) freeChild (.detach (.var .z) (.app .stoup .unit))
  let t := Tree.forget (c.den (PUnit.unit, l))
  have ht := St.tree_init_main ⟨_, Tree.forget_supports ((forkDetach (𝔸 := 𝔸)).supports_den PUnit.unit)⟩
  have he : Tree.forget ((forkDetach (𝔸 := 𝔸)).den PUnit.unit) =
      Tree.node (R := (thrSig 𝔸 (model 𝔸).sig).R) ⟨.inl (.inl SEOp.alloc), v⟩
        (fun a => Tree.forget (c.den (PUnit.unit, a))) := by
    rw [show forkDetach (𝔸 := 𝔸) = .op SEOp.alloc (numT 0) c from rfl, den_op, val_numT]
    simp only [Model.act, actT, CTm.den]
    exact eraseOp (𝔸 := 𝔸) ⟨.inl SEOp.alloc, v⟩ (fun a => c.den (PUnit.unit, a))
  have hs : (model 𝔸).M.PoolStep σ w {l} (σ.setTree Thr.main t) (w.set l v) :=
    PoolStep.base (ht.trans (congrArg some he)) ha (Finset.disjoint_singleton_left.mpr hl.1.1)
  have hn' := hn _ _ (.step hs (.refl _ _))
  have ht' := St.tree_setTree_self (St.main_mem_threads σ)
    ⟨_, Tree.forget_supports (c.supports_den (PUnit.unit, l))⟩
  have hf : ∃ κ, t = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ := by
    exact forkRoot _ _
  obtain ⟨κ, eq⟩ := hf
  exact hn'.2.2 _ _ _ κ (ht'.trans (congrArg some eq))

theorem conflict_changes_heap :
    Result (Conflict.program (𝔸 := 𝔸)) emp .ro ∧
      ∃ σ w, (model 𝔸).M.PoolReaches (closedPool (Conflict.program (𝔸 := 𝔸))) emp σ w ∧
        w ≠ emp ∧ (model 𝔸).M.PoolStuck σ w := by
  obtain ⟨l, _, σ, hs, ht, hb⟩ := conflict_two_steps (emp : Heap 𝔸)
  refine ⟨(conflict emp).1 .ro, σ, _, .step hs (.step ht (.refl _ _)), ?_, hb⟩
  intro h
  have hv := congrArg (fun w : Heap 𝔸 => w.val l) h
  change (if l = l then some (Val.num 0) else none) = none at hv
  simp at hv

end SSA.EffectResults.Proofs
