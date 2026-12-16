module

public import Silmaril.SSA.ConcurrentAudit.Ordered.Defs

/-! D9 in Neel Krishnaswami's open pool model. The positive proof composes
his two sequencing theorems. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit.Proofs

open Nom SepAlg

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] [Nominal A Y] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c c' : Tree (thrSigF A F S).R X} {d d' : X → Tree (thrSigF A F S).R Y}
  {Q : Finset A → Set (X × Part A W F)}

/-- D9 on the pinned open pool order. With the source post and comparison
on that post, the missing condition is exactly safety of the target composite. -/
theorem bind_order_iff (w1 : NomSepAlg.W1 A W) (pers : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (mono : ∀ G G', G ⊆ G' → Q G ⊆ Q G')
    (sd : FunSupports (↑D : Set A) d) (sd' : FunSupports (↑D : Set A) d')
    (le : Pool.Le M sem D c c' p) (hc : M.SafeD sem Q (fun _ => ∅) D c p)
    (hk : ∀ G x p', D ⊆ G → Supports (↑G : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
      (x, p') ∈ Q G → Pool.Le M sem G (d x) (d' x) p') :
    Pool.Le M sem D (c.bind d) (c'.bind d') p ↔ Pool.SafeRet M sem D (c'.bind d') p := by
  refine ⟨fun h => h.safe', fun safe => ?_⟩
  have right := Pool.LeS.bind_right w1 pers he hi hs mono (fun _ _ _ => Set.Subset.rfl)
    sd sd' (Finset.Subset.refl D) hc hk
  exact right.trans (Pool.Le.bind_left w1 pers he hi hs sd' (Finset.Subset.refl D) le right.safe' safe)

end SSA.ConcurrentAudit.Proofs

namespace SSA.ConcurrentAudit.Ordered.Proofs

open Nom SepAlg Ref SSA.Std Machine
open scoped ProdAlg

private theorem ret_sup (D : Finset ℕ) (x : Bit) :
    Supports (↑D : Set ℕ) (Tree.ret x : T.Tr Bit) :=
  supports_ret_of (by rw [supp_choice]; exact Finset.empty_subset _)

theorem source_safe (D : Finset ℕ) :
    I.Mt.SafeD T.sem post (fun _ => ∅) D source input :=
  safeD_ret (ret_sup D first) rfl

private theorem target_sup (D : Finset ℕ) : Supports (↑D : Set ℕ) target := by
  apply Pool.supports_node_fun (sd := D) ?_ ?_ subset_rfl
  · intro π _
    have eq : π • choiceFam I (Γ := []) () = choiceFam I (Γ := []) () :=
      Assn.fam_smul _ π _
    exact congrArg (fun v => (⟨.inl either.kind, v⟩ : U.Act)) eq
  · intro π _ b
    exact Tree.smul_ret π b

private theorem step (w : Heap ℕ) :
    I.Mt.step either w = some (inhaleSet (choiceFam I (Γ := []) ()) w) :=
  withGhostT_step_inhale _ _

theorem prefixes (D : Finset ℕ) : Pool.Le I.Mt T.sem D source target input := by
  refine Pool.LeS.of_cut Heap.w1 mt_equivariant mt_noInvent T.sem_smul
    (ret_sup D first) (target_sup D) (safeD_ret (ret_sup D first) trivial) ?_ ?_
  · refine safeD_base (target_sup D) ?_
    intro g w j
    have nf : I.Mt.step either w ≠ none := by rw [step]; exact Option.some_ne_none _
    refine ⟨nf, fun B b w' st _ => ?_⟩
    obtain ⟨O, eq, h, _, dis⟩ := st
    change I.Mt.step either w = some O at eq
    rw [step] at eq
    rw [← Option.some.inj eq] at h
    obtain rfl := inhaleSet_choice_state (I := I) (Γ := []) () h dis
    exact ⟨_, j, safeD_ret (ret_sup _ b) trivial⟩
  · have hc := Tree.supports_cut (target_sup D)
    unfold target at hc ⊢
    erw [Tree.cut_node] at hc ⊢
    exact RefNom.of_step fun _ w _ => Model.step_choice (I := I) (Γ := []) () _ hc first w

theorem continuation (D : Finset ℕ) (b : Bit) (p : P) (h : (b, p) ∈ post D) :
    Pool.Le I.Mt T.sem D (suffix b) (suffix b) p := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact Pool.LeS.refl (safeD_ret (fun π _ => Tree.smul_ret π ()) trivial)

theorem supported : FunSupports (↑({0} : Finset ℕ) : Set ℕ) suffix := by
  intro π fix x
  cases x with
  | inl => exact Tree.smul_ret π ()
  | inr b =>
    have hs : Supports (↑({0} : Finset ℕ) : Set ℕ) (suffix (.inr b)) :=
      Pool.supports_node_fun (sd := {0}) (fun π hp =>
        congrArg (fun a : ℕ => (⟨.inl (readA a).kind, (readA a).arg⟩ : U.Act)) (hp 0 (by simp)))
        (fun π _ _ => Tree.smul_ret π ()) subset_rfl
    exact hs π fix

theorem embedded :
    (∃ t : I.T Bit, Tree.thrF t = source) ∧
    (∃ t : I.T Bit, Tree.thrF t = target) ∧
    ∀ b, ∃ t : I.T Unit, Tree.thrF t = suffix b := by
  refine ⟨⟨.ret first, Tree.thrF_ret _⟩, ?_, ?_⟩
  · refine ⟨Tree.node either Tree.ret, ?_⟩
    erw [Tree.thrF_node]
    exact congrArg _ (funext fun _ => Tree.thrF_ret _)
  · intro b
    cases b with
    | inl => exact ⟨.ret (), Tree.thrF_ret _⟩
    | inr =>
      refine ⟨Tree.node (readA 0) (fun _ => Tree.ret ()), ?_⟩
      erw [Tree.thrF_node]
      exact congrArg _ (funext fun _ => Tree.thrF_ret _)

theorem target_unsafe (D : Finset ℕ) :
    ¬ I.Mt.SafeD T.sem (fun _ => Set.univ) (fun _ => ∅) D (target.bind suffix) input := by
  intro hs
  erw [target, Tree.bind_node] at hs
  have st : I.Mt.ActStep either emp ∅ (.inr PUnit.unit) emp :=
    ⟨_, step emp, mem_inhaleSet_choice (I := I) (Γ := []) () _ _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
  obtain ⟨w, j, bad⟩ := ((SafeD.unfold hs).base _ _ _ rfl emp emp (join_emp _)).2
    _ _ _ st (Finset.disjoint_empty_left _)
  obtain rfl := (join_func j (join_emp w)).symm
  erw [Tree.ret_bind] at bad
  have nf := ((SafeD.unfold bad).base _ _ _ rfl emp emp (join_emp _)).1
  apply nf
  change I.Mt.step (readA 0) emp = none
  exact (only_step_of (M := I.M) (a := readA (0 : ℕ)) trivial emp).trans rfl

end SSA.ConcurrentAudit.Ordered.Proofs
