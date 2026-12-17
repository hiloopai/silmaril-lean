module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Detached.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Spin

/-!
# A semantic square which forgets the detached identifier

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.Detached

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open SplitJoin (Owned emptyPost)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 Body)

variable {X : Type} [Nominal ℕ X] {f : ℕ → X}

private theorem inv_support : Supports (↑(∅ : Finset ℕ) : Set ℕ) (invariant X) := by
  intro π _
  ext ⟨x, p⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change π⁻¹ • p = emp ↔ p = emp
  rw [← NomSepAlg.smul_emp π⁻¹, smul_left_cancel_iff, NomSepAlg.smul_emp]

private theorem body_support (hf : ∀ (π : FinPerm ℕ) i, π • f i = f (π i)) :
    FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (body f) := by
  rintro π _ (_ | a)
  · erw [Sum.smul_inl, body, launch, Tree.smul_node_mk]
    refine congrArg _ (funext ?_)
    rintro (i | _)
    · erw [Sum.smul_inl, Sum.elim_inl, Tree.smul_node_mk, show π • π⁻¹ • i = i from smul_inv_smul π i]
      refine congrArg _ (funext fun _ => ?_)
      rw [Tree.smul_ret, Sum.smul_inr, Sum.smul_inr, hf]
      erw [FinPerm.apply_inv_self]
    · exact spin_smul π
  · rw [Sum.smul_inr, body, body, tick_smul, Tree.smul_ret, Sum.smul_inr, Sum.smul_inr]

private theorem valid (hf : ∀ (π : FinPerm ℕ) i, π • f i = f (π i))
    (D : Finset ℕ) (x : State X) (arg : Supports (↑D : Set ℕ) (Tree.ret x : (thr ℕ).Tr (State X))) :
    ValidRuns (model ℕ).Mt (thr ℕ).sem
      (fun V => sumPost (Machine.namesPost ∅ V) (Machine.namesPost (invariant X) V))
      (fun _ => ∅) D (body f x) emp := by
  have self := Tree.supports_of_ret arg
  have support := (body_support hf).apply_of (Finset.empty_subset _) self
  have w := Heap.w1 (𝔸 := ℕ)
  have pers := Model.mt_persAct (I := model ℕ) localActD16 w
  have eqv := Model.mt_equivariant (I := model ℕ) equivariantD16
  have ni := Model.mt_noInvent (I := model ℕ) noInventD16 w
  have unit : emp ∈ (thr ℕ).sem emptyPost := Body.mem_sem_emp.mpr rfl
  have unique : ∀ u ∈ (thr ℕ).sem emptyPost, u = emp := fun _ h => Body.mem_sem_emp.mp h
  have post := monotone_sumPost (monotone_namesPost (∅ : Set (Unit × Owned))) (monotone_namesPost (invariant X))
  cases x with
  | inl a =>
    have pr : Precise (thr ℕ).sem emptyPost :=
      fun _ p r h k _ _ => (unique p h).trans (unique r k).symm
    refine ValidRuns.fork w pers eqv ni (thr ℕ).sem_smul support pr
      ⟨emp, emp, unit, join_emp _⟩ (fun _ _ _ _ _ _ => valid_spin _ _) ?_
    intro i _ pc pp p' mc split token
    rw [unique pc mc] at split
    have blank : pp = emp := join_func (join_emp pp) (join_comm split)
    rw [blank] at token
    have name : Supports (↑(insert i D) : Set ℕ) (.inr (.inr (f i)) : Unit ⊕ State X) := by
      intro π fix
      rw [Sum.smul_inr, Sum.smul_inr, hf, fix i (Finset.mem_insert_self ..)]
    have result : Supports (↑(insert i D) : Set ℕ) (Tree.ret (.inr (.inr (f i))) : (thr ℕ).Tr (Unit ⊕ State X)) :=
      supports_ret_selfD16 name
    apply ValidRuns.detach w pers eqv ni (thr ℕ).sem_smul (fun _ _ h => post h)
      (fun _ _ _ => subset_rfl) _ token unique
    · exact ValidRuns.ret result (fun _ _ => ⟨rfl, supp_subset fun π _ => NomSepAlg.smul_emp π⟩)
    · intro π fix
      erw [Tree.smul_node_mk, show π • i = i from fix i (Finset.mem_insert_self ..)]
      refine congrArg _ (funext fun _ => ?_)
      exact result π fix
  | inr a =>
    apply valid_tick (fun _ _ h => post h) (fun _ _ _ => subset_rfl)
    have name : Supports (↑D : Set ℕ) (.inr (.inr a) : Unit ⊕ State X) :=
      fun π fix => congrArg Sum.inr (self π fix)
    exact ValidRuns.ret (supports_ret_selfD16 name) fun _ _ => ⟨rfl, supp_subset fun π _ => NomSepAlg.smul_emp π⟩

private theorem erase_support : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) erase := by
  rintro π _ (_ | _) <;> rfl

private theorem project (x : State ℕ) :
    Tree.bind (source x) (Tree.rmap erase) = target (erase x) := by
  cases x with
  | inl _ =>
    erw [source, body, bind_launch, erase, target, body]
    refine congrArg _ (funext fun _ => ?_)
    rw [Tree.ret_bind]; rfl
  | inr _ => rw [source, body, bind_tick, Tree.ret_bind]; rfl

theorem square : Square (poolEqRuns ℕ) ∅ (invariant ℕ) (invariant Unit) ∅ source target erase where
  exitSupp := fun _ _ => Set.smul_set_empty
  leftSupp := inv_support
  rightSupp := inv_support
  left := body_support fun _ _ => rfl
  right := body_support fun _ _ => rfl
  map := erase_support
  transport := fun _ _ e _ => e
  valid := by
    intro D x p _ arg mem
    rw [show p = emp from mem.1]
    exact valid (fun _ _ => rfl) D x arg
  valid' := by
    intro D x p _ arg mem
    rw [show p = emp from mem.1]
    exact valid (fun _ _ => rfl) D x arg
  commutes := by
    intro D x p base arg mem
    rw [project]
    refine (poolEqRuns ℕ).refl (monotone_sumPost (monotone_namesPost _) (monotone_namesPost _))
      monotone_const mem.2 ?_
    rw [show p = emp from mem.1]
    exact valid (fun _ _ => rfl) D (erase x) (supports_ret_image erase_support base arg)

theorem forgets : ¬ KeepsNames ∅ (invariant ℕ) erase := by
  intro h
  let x : State ℕ := .inr 1
  have zero : supp (𝔸 := ℕ) (erase x) ⊆ ∅ := supp_subset fun _ _ => rfl
  have blank : supp (𝔸 := ℕ) (emp : Owned) ⊆ ∅ := supp_subset fun π _ => NomSepAlg.smul_emp π
  have none := (h x emp rfl).trans (Finset.union_subset (Finset.union_subset subset_rfl zero) blank)
  have eq := (supports_iff_supp.mpr none) (FinPerm.swap 1 2) (by simp)
  have : FinPerm.swap 1 2 1 = 1 := Sum.inr.inj eq
  simp at this

open Pool.UniformSwap

theorem not_joined : ¬ JoinedBatches (invariant ℕ) source := by
  have tail : ∀ n, ¬ Joined {1} (Tree.rounds source n (.inr 1)) := by
    intro n
    induction n with
    | zero => exact fun yes => Finset.singleton_ne_empty _ ((yes 1).1 _ rfl)
    | succ n ih =>
      intro h
      rw [Tree.rounds, source, body, bind_tick, Tree.ret_bind] at h
      exact ih ((joined_node.mp h).2 (Sum.inl PUnit.unit))
  intro all
  obtain ⟨_ | n, ge, h⟩ := all (.inl ()) emp rfl 1
  · omega
  erw [Tree.rounds, source, body, bind_launch] at h
  have pending := (joined_node.mp h).2 (.inl 1)
  have after := (joined_node.mp pending).2 PUnit.unit
  apply tail n
  dsimp only at after
  erw [Tree.ret_bind] at after
  exact after

end Proofs
end
end SSA.Designated.SC.Std.Detached
