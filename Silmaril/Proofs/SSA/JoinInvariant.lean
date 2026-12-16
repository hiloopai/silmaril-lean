module

public import Silmaril.SSA.JoinInvariant.Defs

/-! Pool observations versus the universal safety obligation at a join.
Silmaril proofs of Neel Krishnaswami's *ssa-v2* example N5. -/

public section
namespace SSA.JoinInvariant.Proofs

open Nom SepAlg Machine
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

theorem equivariant (π : FinPerm A) (l : A) (p : Part A (Heap A) A) (hp : p ∈ sem l) :
    π • p ∈ sem (π • l) := by
  obtain ⟨n, hn, rfl⟩ := hp
  refine ⟨n, hn, ?_⟩
  change (π • Heap.single l (.num n), π • (emp : Tok A A)) = _
  rw [Heap.smul_single, Val.smul_num, NomSepAlg.smul_emp]
  rfl

theorem precise (l : A) : Precise sem l := by
  rintro z _ _ ⟨n, _, rfl⟩ ⟨m, _, rfl⟩ ⟨_, hj⟩ ⟨_, hj'⟩
  have e := Heap.join_val (join_comm hj.1) (Std.single_val_self l (.num n))
  have f := Heap.join_val (join_comm hj'.1) (Std.single_val_self l (.num m))
  exact congrArg (part l) (Val.num.inj (Option.some.inj (e.symm.trans f)))

private theorem ret_support : Supports (↑D : Set A) (Tree.ret .unit : Code A) :=
  fun π _ => Tree.smul_ret π _

private theorem finish_support (hl : l ∈ D) : Supports (↑D : Set A) (finish l) := by
  refine Tree.supports_node_const ?_ ret_support
  intro π hπ
  exact congrArg (fun x => (⟨.inl (.inl Std.SEOpD16.read), x⟩ : (thrSigF A A (Std.modelD16 A).sig).Act)) (hπ l hl)

private theorem join_support (hl : l ∈ D) {a : A} (ha : a ∈ D) :
    Supports (↑D : Set A) (Pool.joinN a (finish l)) := by
  refine Tree.supports_node_const ?_ (finish_support hl)
  intro π hπ
  exact congrArg (fun x => (⟨.inr .join, x⟩ : (thrSigF A A (Std.modelD16 A).sig).Act)) (hπ a ha)

private theorem stop_support :
    Supports (↑D : Set A) (Pool.stopN (fun _ => ⊥) : Code A) :=
  Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)

private theorem example_support (hl : l ∈ D) : Supports (↑D : Set A) (exampleTree l) := by
  refine Pool.supports_node_fun ?_ ?_ (Finset.Subset.refl D)
  · intro π hπ
    exact congrArg (fun x => (⟨.inr .fork, (x, x)⟩ : (thrSigF A A (Std.modelD16 A).sig).Act))
      (hπ l hl)
  · intro π hπ x
    cases x with
    | inl a =>
      change π • Pool.joinN a (finish l) = Pool.joinN (π a) (finish l)
      rw [Pool.joinN, Pool.joinN, Tree.smul_node, finish_support hl π hπ]
      rfl
    | inr u => exact stop_support π hπ

private theorem finish_safe {n : ℕ} {P : Set (Part A (Heap A) A)}
    (hl : l ∈ D) (hp : part l n ∈ P) :
    (Std.modelD16 A).Mt.SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅)
      D (finish l) (part l n) := by
  refine safeD_baseRev (finish_support hl) ?_
  intro g w hj
  have e := Heap.join_val hj (Std.single_val_self l (.num n))
  refine ⟨?_, ?_⟩
  · intro bad
    exact Std.read_ne_none_ofD16 e ((Std.mt_stepD16 ..).symm.trans bad)
  · rintro B b w' ⟨_, hs, hm, hb, _⟩ _
    obtain ⟨_, _, rfl⟩ := Std.read_memD16 e ((Std.mt_stepD16 ..).symm.trans hs) hm hb
    exact ⟨_, hj, safeD_retRev ret_support hp⟩

theorem safe {P : Set (Part A (Heap A) A)} (hl : l ∈ D) (hP : sem l ⊆ P) :
    (Std.modelD16 A).Mt.SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅)
      D (exampleTree l) (part l 0) := by
  have hp : part l 0 ∈ sem l := ⟨0, Nat.zero_le _, rfl⟩
  refine safeD_forkRev (example_support hl) (precise l) hp (join_emp _) fun a _ =>
    ⟨safeD_stopRev stop_support hp, ?_⟩
  intro p hj
  have hl' := Finset.mem_insert_of_mem (b := a) hl
  refine safeD_joinRev (join_support hl' (Finset.mem_insert_self ..)) hj ?_
  rintro q hq p' hj'
  have he := join_func hj' (join_comm (join_emp q))
  subst p'
  obtain ⟨n, hn, rfl⟩ := hq
  exact finish_safe (Finset.mem_union_left _ hl') (hP ⟨n, hn, rfl⟩)

theorem observations (hl : l ∈ D) :
    Pool.EquivSRev (Std.modelD16 A).Mt sem (fun _ => ∅) D
      (exampleTree l) (Tree.ret .unit) (part l 0) := by
  let r : Code A := Tree.ret .unit
  have hs : (Std.modelD16 A).Mt.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
      D (exampleTree l) (part l 0) := safe hl (Set.subset_univ _)
  have hr : (Std.modelD16 A).Mt.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
      D (finish l) (part l 0) := finish_safe (P := Set.univ) hl trivial
  have hret : (Std.modelD16 A).Mt.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
      D r (part l 0) := safeD_retRev ret_support trivial
  have h₁ : Pool.EquivSRev (Std.modelD16 A).Mt sem (fun _ => ∅) D
      (exampleTree l) (finish l) (part l 0) := by
    have e : exampleTree l = Tree.node ⟨.inr .fork, (l, l)⟩
        (Pool.fjK (fun _ => ⊥) r (finish l)) := by
      simp only [exampleTree, Pool.fjK, r, Tree.ret_bind]
    rw [e] at hs ⊢
    have h := Pool.EquivSRev.fork_join Heap.w1 Std.mt_equivariantD16 equivariant
      (Tree.childStops_ret PUnit.unit) hs (by rwa [Tree.ret_bind])
    simpa only [Tree.ret_bind] using h
  refine h₁.trans (Pool.EquivSRev.of_cut Heap.w1 Std.mt_equivariantD16 Std.mt_noInventD16
    equivariant (finish_support hl) ret_support hr hret ?_)
  have hmem := Std.agreeNom_readD16 (Std.single_val_self l (.num 0)) D
  rw [Std.act_readD16] at hmem
  have hc : Supports (↑D : Set A) (Tree.op (Std.readAD16 l) : Tree (Std.modelD16 A).sig.R (Val A)) := by
    apply Tree.supports_op
    intro π hπ
    exact congrArg Std.readAD16 (hπ l hl)
  have hh : supp (Heap.single l (.num 0)) ⊆ D := by
    simpa [Heap.supp_single, Val.supp_num] using hl
  let k : Val A → Tree (Std.modelD16 A).sig.R (Tree.End A A (Std.modelD16 A).sig PUnit.{1}) :=
    fun _ => Tree.ret (.inl .unit)
  have hk : FunSupports (↑D : Set A) k := fun π _ _ => Tree.smul_ret π _
  have h := AgreeNom.bind_ret_left Std.mt_equivariantD16 Std.mt_noInventD16 Heap.w1
    hc hh hk hmem
  erw [Tree.op, Tree.bind_node (R := (Std.modelD16 A).sig.R)] at h
  have ek : (fun b : Val A => (Tree.ret b).bind k) = k :=
    funext fun b => Tree.ret_bind b k
  erw [ek] at h
  erw [finish, Tree.cut_node (S := (Std.modelD16 A).sig) (.inl Std.SEOpD16.read)]
  simp only [Tree.cut_ret]
  exact h

/-- In particular the proposed unit-level read-only predicate holds. -/
theorem read_only (hl : l ∈ D) :
    Pool.RoU (Std.modelD16 A).Mt sem (fun _ => ∅) D (exampleTree l) (part l 0) :=
  Or.inl ⟨.unit, observations hl⟩

theorem necessary {P : Set (Part A (Heap A) A)} {tot : Prop}
    {lvl : A → ℕ} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : (Std.modelD16 A).Mt.SafeT tot sem lvl (fun _ _ => {x | x.2 ∈ P})
      (fun _ _ => ∅) D (Tree.forget (exampleTree l)) (part l 0) m O) :
    sem l ⊆ P := by
  erw [exampleTree, Tree.forget_node (S := (Std.modelD16 A).sig) (Fml := A)] at hs
  obtain ⟨x, pc, pp, _, hj, _, hf⟩ := hs.unfold.fork _ rfl
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  obtain ⟨hc, hp⟩ := hf a ha
  change (Std.modelD16 A).Mt.SafeT _ _ _ _ _ _ (Tree.forget
    (Pool.stopN (fun _ => ⊥) : Code A)) _ _ _ at hc
  erw [Pool.stopN, Tree.forget_node (S := (Std.modelD16 A).sig) (Fml := A)] at hc
  obtain ⟨n, _, rfl⟩ := (hc.unfold.stop _ rfl).1
  have val := Heap.join_val hj.1 (Std.single_val_self x (.num n))
  change (Heap.single l (.num 0)).val x = _ at val
  have xl : x = l := by
    by_contra ne
    simp [Heap.single_val, ne] at val
  subst x
  rw [Std.single_val_self] at val
  have nz := Val.num.inj (Option.some.inj val)
  subst n
  have pe := join_cancel (join_comm hj) (join_comm (join_emp _))
  subst pp
  have par := hp _ (join_comm (join_emp (hdl (Heap A) a l)))
  change (Std.modelD16 A).Mt.SafeT _ _ _ _ _ _ (Tree.forget (Pool.joinN a (finish l))) _ _ _ at par
  erw [Pool.joinN, Tree.forget_node (S := (Std.modelD16 A).sig) (Fml := A)] at par
  obtain ⟨y, p, hdlJoin, _, cont⟩ := par.unfold.join a _ rfl
  have eqn := hdl_sub ⟨_, hdlJoin⟩
  change (FMap.single a _).val a = _ at eqn
  rw [FMap.val_single_self] at eqn
  have yl : l = y := congrArg (fun c => c.val) (Option.some.inj eqn)
  subst y
  have he := join_cancel hdlJoin (join_comm (join_emp _))
  subst p
  rintro _ ⟨j, hj, rfl⟩
  have after := cont _ ⟨j, hj, rfl⟩ _ (join_comm (join_emp (part l j)))
  change (Std.modelD16 A).Mt.SafeT _ _ _ _ _ _ (Tree.forget (finish l)) _ _ _ at after
  erw [finish, Tree.forget_node (S := (Std.modelD16 A).sig) (Fml := A)] at after
  let w := Heap.single l (.num j)
  have act : (Std.modelD16 A).Mt.ActStep (Std.readAD16 l) w ∅ (.num j) w := by
    have st := Std.step_read_iffD16.mpr ⟨Std.single_val_self l (.num j), rfl, rfl⟩
    obtain ⟨o, b, hs, hb, hsub, _, hd, he⟩ := step_op_iff.mp st
    cases Tree.ret_inj he
    exact ⟨o, hs, hb, hsub, hd⟩
  obtain ⟨_, _, step⟩ := after.unfold.base (.inl Std.SEOpD16.read) l _ rfl _ _ (join_emp w)
  obtain ⟨z, hz, last⟩ := step _ _ _ act (Finset.disjoint_empty_left _)
  have eq := join_cancel hz (join_emp w)
  subst z
  rw [Tree.forget_ret] at last
  exact last.unfold.ret _ rfl

theorem safe_iff {P : Set (Part A (Heap A) A)} (hl : l ∈ D)
    (lvl : A → ℕ) (m : WithTop ℕ) (O : Finset ℕ) :
    (Std.modelD16 A).Mt.SafeT False sem lvl (fun _ _ => {x | x.2 ∈ P})
      (fun _ _ => ∅) D (Tree.forget (exampleTree l)) (part l 0) m O ↔ sem l ⊆ P := by
  exact ⟨necessary, fun h => (safe hl h).safeT id lvl m O⟩

theorem not_invariant {tot : Prop} {lvl : A → ℕ} {m : WithTop ℕ} {O : Finset ℕ} :
    ¬ (Std.modelD16 A).Mt.SafeT tot sem lvl
      (fun _ _ => {x | x.2 ∈ sem l ∧ x.2 = part l 0})
      (fun _ _ => ∅) D (Tree.forget (exampleTree l)) (part l 0) m O := by
  intro h
  have hp := necessary (P := sem l ∩ {part l 0}) h (show part l 1 ∈ sem l from ⟨1, le_rfl, rfl⟩)
  have e := congrArg (fun p : Part A (Heap A) A => p.1.val l) hp.2
  simp [part, Heap.single_val] at e

theorem not_annotated :
    ¬ (Std.modelD16 A).Mt.SafeDRev sem (fun _ => {x | x.2 ∈ sem l ∧ x.2 = part l 0})
      (fun _ => ∅) D (exampleTree l) (part l 0) := by
  intro hs
  exact not_invariant (hs.safeT (tot := False) id (fun _ => 0) ⊤ ∅)

end SSA.JoinInvariant.Proofs
