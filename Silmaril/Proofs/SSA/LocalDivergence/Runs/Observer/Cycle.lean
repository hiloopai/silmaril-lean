module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Defs
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms

/-!
# Validity and the commuting square for the alternating loop

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.SplitJoin

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom SepAlg Pool Pool.UniformSwap
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] nominalFormula nominalTokens sepOwned

namespace Proofs

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 Body)

variable {X : Type} [Nominal ℕ X] {f : ℕ → X}

private theorem fixed (π : FinPerm ℕ) : π • emptyPost = emptyPost := rfl

private theorem owned_smul (π : FinPerm ℕ) (x : State X) : π • owned x = owned (π • x) := by
  cases x with
  | inl a => exact NomSepAlg.smul_emp _
  | inr pair =>
    obtain ⟨a, i⟩ := pair
    change π • hdl (Heap ℕ) i emptyPost = hdl (Heap ℕ) (π i) emptyPost
    rw [smul_hdl, fixed]

private theorem inv_support : Supports (↑(∅ : Finset ℕ) : Set ℕ) (invariant X) := by
  intro π _
  ext ⟨x, p⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change π⁻¹ • p = owned (π⁻¹ • x) ↔ p = owned x
  rw [← owned_smul, smul_left_cancel_iff]

private theorem body_support (hf : ∀ (π : FinPerm ℕ) i, π • f i = f (π i)) :
    FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (body f) := by
  rintro π _ (a | ⟨a, i⟩)
  · erw [Sum.smul_inl, body, body, Tree.smul_node_mk]
    refine congrArg _ (funext ?_)
    rintro (i | _)
    · change π • Tree.ret (.inr (.inr (a, π⁻¹ • i)) : Unit ⊕ State X) = _
      rw [Tree.smul_ret, Sum.smul_inr, Sum.smul_inr, Prod.smul_mk, smul_inv_smul]
      rfl
    · exact Tree.smul_stopT π
  · erw [Sum.smul_inr, Prod.smul_mk, body, body, joinN, joinN, Tree.smul_node_mk]
    refine congrArg _ (funext fun _ => ?_)
    rw [Tree.smul_ret, Sum.smul_inr, Sum.smul_inl, hf]
    rfl

private theorem valid (hf : ∀ (π : FinPerm ℕ) i, π • f i = f (π i))
    (D : Finset ℕ) (x : State X) (arg : Supports (↑D : Set ℕ) (Tree.ret x : (thr ℕ).Tr (State X))) :
    ValidRuns (model ℕ).Mt (thr ℕ).sem
      (fun V => sumPost (Machine.namesPost ∅ V) (Machine.namesPost (invariant X) V))
      (fun _ => ∅) D (body f x) (owned x) := by
  have self := Tree.supports_of_ret arg
  have support := (body_support hf).apply_of (Finset.empty_subset _) self
  have w := Heap.w1 (𝔸 := ℕ)
  have pers := Model.mt_persAct (I := model ℕ) localActD16 w
  have eqv := Model.mt_equivariant (I := model ℕ) equivariantD16
  have ni := Model.mt_noInvent (I := model ℕ) noInventD16 w
  have unit : emp ∈ (thr ℕ).sem emptyPost := Body.mem_sem_emp.mpr rfl
  have unique : ∀ u ∈ (thr ℕ).sem emptyPost, u = emp := fun _ h => Body.mem_sem_emp.mp h
  cases x with
  | inl a =>
    have pr : Precise (thr ℕ).sem emptyPost :=
      fun _ p r h k _ _ => (unique p h).trans (unique r k).symm
    refine ValidRuns.fork w pers eqv ni (thr ℕ).sem_smul support pr
      ⟨emp, emp, unit, join_emp _⟩ ?_ ?_
    · intro i _ pc _ mc _
      erw [Sum.elim_inr, Tree.stopT_eq]
      exact ValidRuns.stop (fun _ _ _ => subset_rfl) (Tree.stopT_eq ▸ Tree.supports_stopT _) mc
    · intro i _ pc pp p' mc split token
      rw [unique pc mc] at split
      have blank : pp = emp := join_func (join_emp pp) (join_comm split)
      rw [blank] at token
      have idPart := join_func token (join_comm (join_emp _))
      rw [idPart]
      have names : Supports (↑(insert i D) : Set ℕ) (.inr (.inr (a, i)) : Unit ⊕ State X) := by
        intro π fix
        have old := Sum.inl.inj (self π fun j hj => fix j (Finset.mem_insert_of_mem hj))
        exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext old (fix i (Finset.mem_insert_self ..))))
      refine ValidRuns.ret (supports_ret_selfD16 names) fun V sub => ⟨rfl, ?_⟩
      rw [supp_hdl]
      exact Finset.insert_subset (sub (Finset.mem_insert_self ..)) (supp_subset fun π _ => fixed π)
  | inr pair =>
    obtain ⟨a, i⟩ := pair
    refine ValidRuns.join w pers eqv ni (thr ℕ).sem_smul
      (fun _ _ h => monotone_sumPost (monotone_namesPost _) (monotone_namesPost _) h)
      (fun _ _ _ => subset_rfl) support (join_comm (join_emp _)) ?_
    intro r mem p' prod
    rw [unique r mem] at prod
    have blank := join_func prod (join_emp _)
    rw [blank]
    have names : Supports (↑(D ∪ supp r) : Set ℕ) (.inr (.inl (f i)) : Unit ⊕ State X) := by
      intro π fix
      have hi := congrArg Prod.snd (Sum.inr.inj (self π fun j hj => fix j (Finset.mem_union_left _ hj)))
      exact congrArg Sum.inr (congrArg Sum.inl ((hf π i).trans (congrArg f hi)))
    exact ValidRuns.ret (supports_ret_selfD16 names) fun _ _ => ⟨rfl, supp_subset fun π _ => NomSepAlg.smul_emp π⟩

private theorem erase_support : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) erase := by
  rintro π _ (a | ⟨a, i⟩) <;> rfl

private theorem erase_owned (x : State ℕ) : owned (erase x) = owned x := by
  cases x <;> rfl

private theorem project (x : State ℕ) :
    Tree.bind (source x) (Tree.rmap erase) = target (erase x) := by
  cases x with
  | inl a =>
    erw [source, body, Tree.bind_node, erase, target, body]
    refine congrArg _ (funext ?_)
    rintro (i | _)
    · erw [Sum.elim_inl, Tree.ret_bind]; rfl
    · erw [Sum.elim_inr, Tree.stopT_bind]; rfl
  | inr pair =>
    obtain ⟨a, i⟩ := pair
    erw [source, body, joinN, Tree.bind_node, erase, target, body, joinN]
    refine congrArg _ (funext fun _ => ?_)
    erw [Tree.ret_bind]; rfl

theorem square : Square (poolEqRuns ℕ) ∅ (invariant ℕ) (invariant Unit) ∅ source target erase where
  exitSupp := fun _ _ => Set.smul_set_empty
  leftSupp := inv_support
  rightSupp := inv_support
  left := body_support fun _ _ => rfl
  right := body_support fun _ _ => rfl
  map := erase_support
  transport := fun x _ e _ => e.trans (erase_owned x).symm
  valid := by
    intro D x p _ arg mem
    rw [show p = owned x from mem.1]
    exact valid (fun _ _ => rfl) D x arg
  valid' := by
    intro D x p _ arg mem
    rw [show p = owned x from mem.1]
    exact valid (fun _ _ => rfl) D x arg
  commutes := by
    intro D x p base arg mem
    rw [project]
    refine (poolEqRuns ℕ).refl (monotone_sumPost (monotone_namesPost _) (monotone_namesPost _))
      monotone_const mem.2 ?_
    rw [show p = owned x from mem.1, ← erase_owned x]
    exact valid (fun _ _ => rfl) D (erase x) (supports_ret_image erase_support base arg)

end Proofs
end
end SSA.Designated.SC.Std.SplitJoin
