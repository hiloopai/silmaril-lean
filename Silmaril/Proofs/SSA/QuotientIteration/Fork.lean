module

public import Silmaril.SSA.QuotientIteration.Fork.Defs
import Silmaril.SSA.PoolBisim.Thms

public section

namespace Silmaril.SSA.QuotientIteration.Fork.Proofs

open _root_.SSA Nom SepAlg PoolBisim PoolBisimCounter
open scoped PoolBisimCounter

theorem hyp : Hypotheses M sem :=
  ⟨w1, fun a => (localAct .block a).persAct, equivariant .block, noInvent .block, sem_smul⟩

private theorem halt_safe {D : Finset ℤ} (known : Supports (↑D : Set ℤ) waiting) (p : Share) :
    Pool.SafeRet M sem D waiting p := by
  apply Machine.safeD_base known
  intro g w _
  refine ⟨by simp [M, machine], ?_⟩
  rintro B b w' ⟨O, eq, mem, _⟩ _
  have : O = ∅ := Option.some.inj eq.symm
  cases this
  exact mem.elim

theorem stay_safe : Safe M sem stay := by
  obtain ⟨d, h⟩ := stay.2
  exact ⟨d, halt_safe h emp⟩

theorem inc_safe : Safe M sem inc := by
  obtain ⟨d, hd⟩ := inc.2
  obtain ⟨s, hs⟩ := stay.2
  let a : sig.Act := ⟨.grow, ()⟩
  let D := d ∪ s ∪ supp (𝔸 := ℤ) a
  have k : Supports (↑D : Set ℤ) growing := hd.mono (by simp [D])
  have k' : Supports (↑D : Set ℤ) waiting :=
    hs.mono (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left))
  refine ⟨D, Machine.safeD_base k ?_⟩
  intro g w join
  refine ⟨by simp [M, machine], ?_⟩
  rintro B b w' ⟨O, eq, mem, names, disj⟩ fresh
  obtain ⟨r, h⟩ := (localAct .block a).frame (by simp [machine, a]) join eq mem names
    (fresh.mono_right Finset.subset_union_right) disj
  exact ⟨r, h, halt_safe (k'.mono (by simp)) _⟩

theorem parents_eq : toPool M sem inc = toPool M sem stay :=
  eq_of_bisim hyp inc_safe stay_safe (parents_bisim .block)

private theorem start_val : start.val = spawn (Tree.ret ()) := by
  apply Tree.fs_val (s := ∅)
  intro π _
  unfold spawn
  erw [Tree.smul_node_mk]
  congr 1
  funext r
  cases r with
  | inl a => exact Tree.smul_ret π ()
  | inr u =>
    change π • child = child
    unfold child perform
    erw [Tree.smul_node_mk]
    simp only [Tree.smul_bot]
    rfl

private theorem spawn_bind (k : Code Unit) :
    (FsTree.bind start (fun _ => k)).val = spawn k.val := by
  rw [FsTree.bind_val _ (FsTree.adm_const k), start_val]
  unfold spawn
  erw [Tree.bind_node]
  congr 1
  funext r
  cases r with
  | inl a => exact Tree.ret_bind _ _
  | inr u =>
    change Tree.bind child _ = child
    unfold child perform
    erw [Tree.bind_node]
    simp [Tree.bot_bind]

theorem bind_gap :
    toPool M sem (FsTree.bind start (fun _ => inc)) ≠ toPool M sem (FsTree.bind start (fun _ => stay)) := by
  intro he
  obtain ⟨s, h⟩ := Quotient.exact he
  have wrong := (h emp).1
  rw [spawn_bind, spawn_bind] at wrong
  exact (counterexample .block s).2 wrong

theorem not_localEnabled : ¬ LocalEnabled M := by
  intro hl
  apply bind_gap
  refine toPool_eq_of_bisim hyp.w1 hyp.persistent hyp.equivariant hyp.noInvent hyp.formulas hl ?_
  rw [spawn_bind, spawn_bind]
  exact spawn_bisim .block

theorem body_adm (k : Code Unit) : FsTree.Adm (body k) :=
  FsTree.adm_elim (FsTree.adm_const _) (FsTree.adm_const _)

theorem bodies_eq (i : PC) : toPool M sem (body inc i) = toPool M sem (body stay i) := by
  cases i with
  | inl => rfl
  | inr =>
    exact bind_congr hyp inc_safe stay_safe parents_eq
      (Lift.pure Sum.inl FsFun.inl) (Lift.pure Sum.inl FsFun.inl)

-- Unfolding twice suffices. The second state never returns another state.
private theorem run_body (k : Code Unit) : FsTree.dagger (body k) (.inl ()) =
    FsTree.bind start (fun _ => k) := by
  let go : Unit ⊕ PC → Code Unit := Sum.elim FsTree.ret (FsTree.dagger (body k))
  have adm : FsTree.Adm go := FsTree.adm_elim FsTree.adm_ret (FsTree.adm_dagger (body_adm k))
  have exit : FsTree.dagger (body k) (.inr ()) = k := by
    rw [FsTree.dagger_fix _ (body_adm k)]
    change FsTree.bind (FsTree.bind k (fun x => FsTree.ret (Sum.inl x))) go = k
    rw [FsTree.bind_assoc k (FsTree.adm_comp FsTree.adm_ret FsFun.inl) adm]
    simp only [FsTree.ret_bind _ adm]
    exact FsTree.bind_ret k
  rw [FsTree.dagger_fix _ (body_adm k)]
  change FsTree.bind (FsTree.bind start (fun _ => FsTree.ret (.inr (.inr ())))) go = _
  rw [FsTree.bind_assoc start (FsTree.adm_const _) adm]
  simp only [FsTree.ret_bind _ adm, go, Sum.elim_inr, exit]

theorem loop_gap :
    toPool M sem (FsTree.dagger (body inc) (.inl ())) ≠
      toPool M sem (FsTree.dagger (body stay) (.inl ())) := by
  rw [run_body, run_body]
  exact bind_gap

theorem start_unsafe : ¬ Safe M sem start := by
  rintro ⟨D, h⟩
  rw [start_val] at h
  exact not_safe .block _ _ _ _ _ h

theorem no_bind :
    ¬ ∃ B : Class Unit → (Unit → Class Unit) → Class Unit,
      ∀ (m : Code Unit) (f : Unit → Code Unit), FsTree.Adm f →
        B (toPool M sem m) (fun x => toPool M sem (f x)) = toPool M sem (FsTree.bind m f) := by
  rintro ⟨B, rule⟩
  apply bind_gap
  rw [← rule start _ (FsTree.adm_const inc), ← rule start _ (FsTree.adm_const stay), parents_eq]

theorem no_dagger :
    ¬ ∃ D : (PC → Class (Unit ⊕ PC)) → PC → Class Unit,
      ∀ f : PC → Code (Unit ⊕ PC), FsTree.Adm f → ∀ i,
        D (fun x => toPool M sem (f x)) i = toPool M sem (FsTree.dagger f i) := by
  rintro ⟨D, rule⟩
  apply loop_gap
  rw [← rule _ (body_adm inc), ← rule _ (body_adm stay), funext bodies_eq]

end Silmaril.SSA.QuotientIteration.Fork.Proofs
