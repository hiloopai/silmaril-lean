module

public import Silmaril.SSA.LocalDivergence.Standard.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Labels
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

/-!
# Infinite branching in a directly typed standard label

The numbers returned by a ghost inhale survive every renaming.
Neel Krishnaswami's heap and typed thread machine are unchanged.
See NOTICES/KrishnaswamiSSA.
-/

namespace SSA.LocalDivergence.Standard.Proofs
open Nom Pool Ref SSA.Std SepAlg
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

public theorem arbitraryValue_typed :
    CDer (specs A) (eff A) (ax A)
      (.lab .part (.arr (.base SBase.val) .top Fx.one) (arbitraryValue A)
        (.arr .unit .top (Fx.both Fx.none Fx.one))) := by
  unfold arbitraryValue
  apply CDer.lam .part (𝓔 := eff A) (ε := Fx.both Fx.none Fx.one)
  apply CDer.inhale (𝓔 := eff A) (ε := Fx.one)
  exact CDer.conseq .part (CDer.app .part (CDer.stoup .part) (.var .z) (Fx.le_refl _))
    (fun _ _ _ => trivial)

variable {A}

private noncomputable def f : Fam A (Val A) (Heap A) :=
  (Assn.emp (I := model A) (Γ := [(.base SBase.val), .unit])).fam ((), ())

private theorem step_inhale (w : Heap A) :
    (model A).Mt.step ⟨.inr (.inhale (.base SBase.val)), f⟩ w = some (inhaleSet f w) :=
  Machine.withGhostT_step_inhale (M₀ := (model A).mach) (El := TyDen (model A).base)
    (s := .base SBase.val) f w

private theorem number_mem (n : ℕ) (w : Heap A) :
    Res.mk ∅ (.num n, w) ∈ inhaleSet (f (A := A)) w := by
  have hn : supp (𝔸 := A) ((Val.num n, emp) : Val A × Heap A) = ∅ := by
    simp [supp_prod, NomSepAlg.supp_emp, Val.supp_eq]
  refine ⟨.num n, emp, w, rfl, join_emp w, ?_, ?_⟩ <;> simp [hn]

private theorem infinite (w : Heap A) : (inhaleSet (f (A := A)) w).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Res.mk ∅ (.num n, w))
    ?_ (fun n => number_mem n w)
  intro m n h
  obtain ⟨π, hp, _⟩ := Res.mk_eq_mk.mp h
  exact Val.num.inj (congrArg Prod.fst hp)

public theorem arbitraryValue_not_finiteGhosts : ¬ FiniteGhosts (arbitraryValue A) :=
  fun h => infinite emp (h.1 ((), ()) emp)

private theorem den :
    (arbitraryValue A).den () () =
      Tree.node (⟨.inl (.inr (.inhale (.base SBase.val))), f⟩ : (thrSigF A (Fml A) (model A).sig).Act)
        Tree.ret := by
  simp only [arbitraryValue, CTm.den, Model.val, Model.var]
  change Tree.bind (Tree.thrF (𝔸 := A) (Fml := Fml A) ((model A).inhale (.base SBase.val) f)) Tree.ret = _
  rw [Tree.bind_ret]
  refine (Tree.thrF_node_mk (S := (model A).sig) (.inr (.inhale (.base SBase.val))) f Tree.ret).trans ?_
  exact congrArg (Tree.node _) (funext fun x => Tree.thrF_ret x)

public theorem arbitraryValue_choices (i : A) :
    ¬ FiniteChoices (model A).Mt (Cfg.one Tbl.nil i ((arbitraryValue A).den () ()) emp none) := by
  intro hc
  rw [den] at hc
  exact infinite emp (hc _ _ _ _ _ (FMap.val_single_self _ _) _ (step_inhale _))

private noncomputable abbrev initial (i : A) : Cfg A (model A).sig (Heap A) (Fml A) (Val A) :=
  Cfg.one Tbl.nil i ((arbitraryValue A).den () ()) emp none

private noncomputable abbrev result (i : A) (n : ℕ) :=
  (initial i).setThr i (Tree.ret (Val.num n)) emp

private theorem fits (i : A) : FitsAt (thr A).sem (initial i) emp emp :=
  fitsAt_closed (join_emp emp)

private theorem safe (i : A) :
    SafeRet (model A).Mt (thr A).sem {i} ((arbitraryValue A).den () ()) emp := by
  have h0 : supp (𝔸 := A) (() : (model A).env []) ∪ supp (𝔸 := A) (() : (model A).lab (.arr .unit)) ⊆ {i} := by
    rw [supp_unit]
    simp
  have he : supp (𝔸 := A) (emp : Part A (Heap A) (Fml A)) ⊆ {i} := by simp [NomSepAlg.supp_emp]
  have hs := valid (arbitraryValue_typed A) () () (emp, Obs.none) trivial {i} h0 he
  exact hs.conseq (fun _ _ _ => trivial) (fun _ => Set.Subset.rfl)

private theorem supports (i : A) : Supports (↑({i} : Finset A) : Set A) (initial i) :=
  Cfg.supports_iff.mpr ⟨Tbl.supports_nil,
    FMap.supports_single (by simp) (supports_pair (safe i).unfold.sup (fun π _ => NomSepAlg.smul_emp π)),
    FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩

private theorem take_number (i : A) (n : ℕ) :
    ∃ N, Step (model A).Mt (thr A).sem (initial i) emp i ∅ N (result i n) := by
  have ht : (initial i).pool.val i = some ((arbitraryValue A).den () (), emp) := FMap.val_single_self _ _
  obtain ⟨r, hb, hj⟩ := (fits i).prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  rw [den] at ht
  have ha : (model A).Mt.ActStep ⟨.inr (.inhale (.base SBase.val)), f⟩ emp ∅ (Val.num n) emp :=
    ⟨_, step_inhale emp, number_mem n emp, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  exact ⟨_, Step.base ht hb hj ha hj.1⟩

private theorem different (i : A) : Function.Injective (result i) := by
  intro m n he
  have ht := congrArg (fun σ => σ.pool.val i) he
  simp only [result, Cfg.setThr, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at ht
  exact Val.num.inj (Tree.ret_inj ht.1)

public theorem not_finiteBranching :
    ¬ FiniteBranching (model A).Mt (thr A).sem ((model A).lab (.arr (.base SBase.val))) := by
  intro h
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  obtain ⟨s, hs⟩ := h {i} (initial i) emp ((safe i).good_one ⟨_, fits i⟩)
    (supports i) (by simp [NomSepAlg.supp_emp])
  classical
  refine Set.infinite_of_injective_forall_mem (different i) ?_ (s.image Prod.snd).finite_toSet
  intro n
  obtain ⟨N, hstep⟩ := take_number i n
  obtain ⟨π, hπ, hm⟩ := hs i ∅ N (result i n) hstep (Finset.disjoint_empty_left _)
  have he : π • result i n = result i n := by
    unfold result
    rw [Cfg.smul_setThr, supports i π hπ, hπ i (Finset.mem_singleton_self i),
      Tree.smul_ret, Val.smul_num, NomSepAlg.smul_emp]
  exact Finset.mem_image.mpr ⟨_, hm, he⟩

end SSA.LocalDivergence.Standard.Proofs
