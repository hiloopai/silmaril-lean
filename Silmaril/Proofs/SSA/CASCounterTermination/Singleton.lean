module

public import Silmaril.Proofs.SSA.CASCounterTermination.Program
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

/-! Inverting pool steps from a state with just the main thread. -/

@[expose] public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A]

abbrev Config (A : Type) [DecidableEq A] := St A (Atomic.asig A) (Val A) × Views A

noncomputable abbrev solo (p : Code A) (V : RA.View A) : Config A :=
  (St.init p, Views.init V)

variable {p q : Code A} {i : Thr A} {m n : Mem A} {V : RA.View A}
    {B : Finset A} {d : Config A} {k : (Atomic.asig A).Kind} {a : (Atomic.asig A).Arg k}
    {κ : (Atomic.asig A).Ret k → Code A}

omit [Infinite A] in
theorem actor (hs : HasSupp p) (here : (St.init p).tree i = some q) :
    i = Thr.main ∧ q = p := by
  cases i with
  | inl l => cases here
  | inr u => exact ⟨rfl, Option.some.inj (here.symm.trans (St.tree_init_main hs))⟩

theorem first_supp (l : A) : HasSupp (first l (.num 0)) := by
  have hs := supported (A := A)
  rw [start_eq] at hs
  exact hasSupp_sub hs l

omit [Infinite A] in
theorem enabled (hs : HasSupp p) (eq : p = Tree.node ⟨.inl k, a⟩ κ) :
    (St.init p).Enabled Thr.main :=
  ⟨_, (St.tree_init_main hs).trans (congrArg some eq),
    (St.init p).enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩

theorem node_step (hs : HasSupp p) (hp : p = Tree.node ⟨.inl k, a⟩ κ) :
    RPoolStep (Atomic.mach A) (solo p V) m B d n ↔
      ∃ b U, (Atomic.mach A).ActStep ⟨k, (a, V)⟩ m B (b, U) n ∧
        Disjoint B (supp (St.init p)) ∧ Disjoint B (supp (Views.init V)) ∧
        d = solo (κ b) U := by
  constructor
  · intro step
    cases step
    all_goals
      obtain ⟨rfl, eq⟩ := actor hs ‹(St.init p).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj (eq.trans hp))
      cases kinds
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj (eq.trans hp)
    exact ⟨_, _, by assumption, by assumption, by assumption, rfl⟩
  · rintro ⟨b, U, act, fresh, new, rfl⟩
    exact .base ((St.tree_init_main hs).trans (congrArg some hp)) act fresh new

theorem ret_step (hs : HasSupp p) {x : Val A} (hp : p = Tree.ret x) :
    ¬ RPoolStep (Atomic.mach A) (solo p V) m B d n := by
  intro step
  cases step
  all_goals
    obtain ⟨_, eq⟩ := actor hs ‹(St.init p).tree _ = _›
    exact Tree.ret_ne_node _ _ _ (eq.trans hp).symm

theorem pool_support : supp (𝔸 := A) (St.init (program A)) = ∅ := by
  apply Finset.subset_empty.mp
  apply Nom.supp_subset
  intro π hπ
  rw [St.init, St.smul_mk, Tree.smul_fs, closed π hπ, FMap.smul_empty, FMap.smul_empty]

theorem views_support (V : RA.View A) : supp (𝔸 := A) (Views.init V) = supp V := by
  unfold Views.init Views.mk
  erw [supp_prod, supp_prod, FMap.supp_empty, Finset.union_empty]

theorem alloc (l : A) (t : ℕ) (ht : 0 < t) (hm : l ∉ supp m) (hv : l ∉ supp V) :
    RPoolStep (Atomic.mach A) (initial V) m {l}
      (solo (first l (.num 0)) (V.set l t)) (wr m l t ht (.num 0) V) := by
  refine (node_step supported start_eq).2 ⟨l, V.set l t, ?_, ?_, ?_, rfl⟩
  · refine ⟨_, (Atomic.step_allocAt ..).trans (RAV.step_alloc ..),
      ⟨l, t, ht, hm, by simp [Val.supp_num], hv, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hm⟩
    change {l} ⊆ supp ((l, V.set l t), wr m l t ht (.num 0) V)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  · rw [pool_support]; exact Finset.disjoint_empty_right _
  · rw [views_support]; exact Finset.disjoint_singleton_left.mpr hv

end SSA.CASCounterTermination.Proofs
