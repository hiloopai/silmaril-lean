module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Validity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees

/-!
# The full body square with erasure of a detached ID

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 Body)
open SplitJoin (emptyPost)
open Child

variable {X : Type} [Nominal ℕ X] {f : ℕ → X}

private theorem inv_support : Supports (↑names : Set ℕ) (invariant X) := by
  intro π fix
  have lock := (supports_iff_supp.mpr start.part) π fix
  ext ⟨x, p⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  cases x with
  | inl s =>
    change π⁻¹ • p = share false ↔ p = share false
    rw [inv_smul_eq_iff, lock]
  | inr x =>
    change π⁻¹ • p = emp ↔ p = emp
    rw [inv_smul_eq_iff, NomSepAlg.smul_emp]

private theorem pre_support : Supports (↑names : Set ℕ) pre := by
  intro π fix
  change (⟨.lock (1 / 2) _ _ (π 0) (.ptAny (π 1)) 0, 0⟩ : _root_.SSA.Std.Fml ℕ) = pre
  rw [fix 0 (by simp [names]), fix 1 (by simp [names])]
  rfl

private theorem sender (s : Stage) : ValidRuns (model ℕ).Mt (thr ℕ).sem
    (fun _ => ∅) (fun _ => (thr ℕ).sem emptyPost) names
    (Tree.bind (run s) (fun _ => ⊥) : (thr ℕ).Tr X) (share false) := by
  have w := Heap.w1 (𝔸 := ℕ)
  apply ValidRuns.bind w (Model.mt_persAct localActD16 w) (Model.mt_equivariant equivariantD16)
    (Model.mt_noInvent noInventD16 w) (thr ℕ).sem_smul (fun π _ _ => Tree.smul_bot π) subset_rfl
    ((validity s).conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _)
  exact fun _ _ _ _ _ h => h.elim

private theorem body_support (hf : ∀ (π : FinPerm ℕ) i, π • f i = f (π i)) :
    FunSupports (↑names : Set ℕ) (parent f) := by
  rintro π fix (s | a)
  · erw [Sum.smul_inl, parent, launch, Tree.smul_node_mk,
      show π • (pre, emptyPost) = (pre, emptyPost) from Prod.ext (pre_support π fix) rfl]
    refine congrArg _ (funext ?_)
    rintro (i | _)
    · erw [Sum.smul_inl, Sum.elim_inl, detach, Tree.smul_node_mk, show π • π⁻¹ • i = i from smul_inv_smul π i]
      refine congrArg _ (funext fun _ => ?_)
      rw [Tree.smul_ret, Sum.smul_inr, Sum.smul_inr, hf]
      erw [FinPerm.apply_inv_self]
    · exact (sender (X := Unit ⊕ Input X) s).sup π fix
  · erw [Sum.smul_inr, parent, flip, Tree.smul_node_mk]
    refine congrArg _ (funext ?_)
    rintro (_ | _) <;> exact Tree.smul_ret _ _

private theorem valid (hf : ∀ (π : FinPerm ℕ) i, π • f i = f (π i))
    {D : Finset ℕ} {x : Input X} {p : Owned} (base : names ⊆ D)
    (arg : Supports (↑D : Set ℕ) (Tree.ret x : (thr ℕ).Tr (Input X))) (mem : (x, p) ∈ invariant X) :
    ValidRuns (model ℕ).Mt (thr ℕ).sem
      (fun V => sumPost (Machine.namesPost ∅ V) (Machine.namesPost (invariant X) V))
      (fun _ => ∅) D (parent f x) p := by
  have self := Tree.supports_of_ret arg
  have support := (body_support hf).apply_of base self
  have w := Heap.w1 (𝔸 := ℕ)
  have pers := Model.mt_persAct (I := model ℕ) localActD16 w
  have eqv := Model.mt_equivariant (I := model ℕ) equivariantD16
  have ni := Model.mt_noInvent (I := model ℕ) noInventD16 w
  have post := monotone_sumPost (monotone_namesPost (∅ : Set (Unit × Owned))) (monotone_namesPost (invariant X))
  cases x with
  | inl s =>
    rw [show p = share false from mem]
    refine ValidRuns.fork w pers eqv ni (thr ℕ).sem_smul support (_root_.SSA.Std.precise pre)
      ⟨share false, emp, pre_sem.mpr rfl, join_emp _⟩ ?_ ?_
    · intro i _ pc _ mc _
      rw [pre_sem.mp mc]
      exact (sender s).mono (base.trans (Finset.subset_insert i D))
    intro i _ pc pp p' mc split token
    rw [pre_sem.mp mc] at split
    have blank : pp = emp := join_cancel (join_comm split) (join_comm (join_emp _))
    rw [blank] at token
    have name : Supports (↑(insert i D) : Set ℕ) (.inr (.inr (f i)) : Unit ⊕ Input X) := by
      intro π fix
      rw [Sum.smul_inr, Sum.smul_inr, hf, fix i (Finset.mem_insert_self ..)]
    have result : Supports (↑(insert i D) : Set ℕ) (Tree.ret (.inr (.inr (f i))) : (thr ℕ).Tr (Unit ⊕ Input X)) :=
      supports_ret_selfD16 name
    apply ValidRuns.detach w pers eqv ni (thr ℕ).sem_smul (fun _ _ h => post h)
      (fun _ _ _ => subset_rfl) _ token (fun _ h => Body.mem_sem_emp.mp h)
    · exact ValidRuns.ret result (fun _ _ => ⟨rfl, supp_subset fun π _ => NomSepAlg.smul_emp π⟩)
    · intro π fix
      erw [Tree.smul_node_mk, show π • i = i from fix i (Finset.mem_insert_self ..)]
      exact congrArg _ (funext fun _ => result π fix)
  | inr a =>
    rw [show p = emp from mem]
    have name : Supports (↑D : Set ℕ) (.inr (.inr a) : Unit ⊕ Input X) :=
      fun π fix => congrArg Sum.inr (self π fix)
    apply ValidRuns.base w pers eqv ni (thr ℕ).sem_smul (fun _ _ h => post h)
      (fun _ _ _ => subset_rfl) support
    intro _ z j
    refine ⟨Option.ne_none_iff_exists'.mpr ⟨_, (model ℕ).flipS.step_eq _⟩, ?_⟩
    rintro _ b _ ⟨o, act, e, sub, dis⟩ _
    have same := ((model ℕ).flipS.of_step_op (Machine.step_op_iff.mpr
      ⟨o, b, act, e, sub, by rw [(model ℕ).flipS.supp_ch]; simp, dis, rfl⟩)).2.1
    rw [same]
    refine ⟨_, j, ?_⟩
    have ret : ValidRuns (model ℕ).Mt (thr ℕ).sem
        (fun V => sumPost (Machine.namesPost ∅ V) (Machine.namesPost (invariant X) V))
        (fun _ => ∅) D (Tree.ret (.inr (.inr a)) : (thr ℕ).Tr (Unit ⊕ Input X)) emp :=
      ValidRuns.ret (supports_ret_selfD16 name) (fun _ _ => ⟨rfl, supp_subset fun π _ => NomSepAlg.smul_emp π⟩)
    cases b <;> exact ret.mono (Finset.subset_union_left.trans Finset.subset_union_left)

private theorem erase_support : FunSupports (↑names : Set ℕ) erase := by
  rintro π _ (_ | _) <;> rfl

private theorem transport {x : Input ℕ} {p : Owned} (h : (x, p) ∈ invariant ℕ) :
    (erase x, p) ∈ invariant Unit := by cases x <;> exact h

theorem square : Square (poolEqRuns ℕ) ∅ (invariant ℕ) (invariant Unit) names source target erase where
  exitSupp := fun _ _ => Set.smul_set_empty
  leftSupp := inv_support
  rightSupp := inv_support
  left := body_support fun _ _ => rfl
  right := body_support fun _ _ => rfl
  map := erase_support
  transport := fun _ _ e _ => transport e
  valid := fun _ _ _ base arg mem => valid (fun _ _ => rfl) base arg mem.1
  valid' := fun _ _ _ base arg mem => valid (fun _ _ => rfl) base arg mem.1
  commutes := by
    intro D x p base arg mem
    rw [project]
    refine (poolEqRuns ℕ).refl (monotone_sumPost (monotone_namesPost _) (monotone_namesPost _))
      monotone_const mem.2 ?_
    exact valid (fun _ _ => rfl) base (supports_ret_image erase_support base arg) (transport mem.1)

theorem forgets : ¬ KeepsNames names (invariant ℕ) erase := by
  intro h
  let x : Input ℕ := .inr 3
  have none := (h x emp rfl).trans (Finset.union_subset (Finset.union_subset subset_rfl
    (supp_subset fun _ _ => rfl)) (supp_subset fun π _ => NomSepAlg.smul_emp π))
  have eq := (supports_iff_supp.mpr none) (FinPerm.swap 3 4) (by simp [names]; exact ⟨rfl, rfl, rfl⟩)
  have : FinPerm.swap 3 4 3 = 3 := Sum.inr.inj eq
  simp at this

open Pool.UniformSwap

theorem not_joined : ¬ JoinedBatches (invariant ℕ) source := by
  have tail : ∀ n, ¬ Joined {3} (Tree.rounds source n (.inr 3)) := by
    intro n
    induction n with
    | zero => exact fun yes => Finset.singleton_ne_empty _ ((yes 1).1 _ rfl)
    | succ n ih =>
      intro h
      rw [Tree.rounds, source, parent, bind_flip, Tree.ret_bind] at h
      exact ih ((joined_node.mp h).2 (Sum.inl PUnit.unit))
  intro all
  obtain ⟨_ | n, ge, h⟩ := all (.inl (.count 0)) (share false) rfl 1
  · omega
  erw [Tree.rounds, source, parent, bind_launch] at h
  have after := (joined_node.mp ((joined_node.mp h).2 (.inl 3))).2 PUnit.unit
  apply tail n
  dsimp only at after
  erw [Tree.ret_bind] at after
  exact after

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
