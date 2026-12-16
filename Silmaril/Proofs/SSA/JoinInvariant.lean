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

end SSA.JoinInvariant.Proofs
