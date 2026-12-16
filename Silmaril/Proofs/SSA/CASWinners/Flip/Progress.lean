module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Plan

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {c : St A (Atomic.asig A) X × Views A} {m : Mem A} {k : ℕ}

omit [Infinite A] in
theorem Budget.not_bot (h : Budget c m k) : ¬ ∃ i, c.1.tree i = some ⊥ := by
  obtain ⟨main, plan, kids, _⟩ := h
  rintro ⟨i, here⟩
  rcases kids.actor main here with ⟨_, eq⟩ | ⟨_, _, _, _, _, _, eq⟩ | eq
  · cases plan <;> first | exact Tree.bot_ne_ret _ eq | exact Tree.bot_ne_node _ _ eq
  all_goals exact Tree.bot_ne_node _ _ eq

theorem Budget.not_fault (h : Budget c m k) : ¬ RPoolFault (Atomic.mach A) c m := by
  obtain ⟨main, plan, kids, seen⟩ := h
  rename_i σ vs o D B uCost u
  intro bad
  cases bad
  all_goals
    have here := ‹σ.tree _ = _›
    rcases kids.actor main here with ⟨rfl, eq⟩ | ⟨i, l, v, rfl, busy, rfl, eq⟩ | eq
  all_goals try
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  case base.inr.inl.refl =>
    rename_i fault
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    obtain ⟨_, loc, _, _, hc⟩ := seen l rfl
    exact ((Atomic.step_cas ..).trans (Atomic.acc_some loc (hc i busy))).trans_ne
      (Option.some_ne_none _) fault
  all_goals
    cases plan <;> first
      | exact Tree.ret_ne_node _ _ _ eq.symm
      | have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
        cases kinds
  case base.inl.alloc.refl =>
    rename_i fault
    exact (RAV.step_alloc ..).trans_ne (Option.some_ne_none _) fault
  case base.inl.unshare.refl =>
    rename_i fault
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    obtain ⟨_, loc, _, hm, _⟩ := seen _ rfl
    exact ((Atomic.step_unshare ..).trans (Atomic.acc_some loc hm)).trans_ne (Option.some_ne_none _) fault
  case base.inl.free.refl =>
    rename_i fault
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    obtain ⟨_, loc, _, hm, _⟩ := seen _ rfl
    exact (RAV.step_free loc hm).trans_ne (Option.some_ne_none _) fault
  case join.inl.join.refl =>
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    exact ‹¬ σ.Joinable _› (St.joinable_iff.2 (kids.mode _ ‹_ ∈ D›))

-- Produce an enabled thread and a real step, with private names
-- chosen outside the entire configuration.
private def Move (c : St A (Atomic.asig A) X × Views A) (m : Mem A) : Prop :=
  (∃ i, c.1.Enabled i) ∧ ∃ B d n, RPoolStep (Atomic.mach A) c m B d n

private theorem base_move {σ : St A (Atomic.asig A) X} {vs : Views A} {i : Thr A}
    {op : (Atomic.asig A).Kind} {arg : (Atomic.asig A).Arg op}
    {κ : (Atomic.asig A).Ret op → Program A X}
    (ok : ¬ RPoolFault (Atomic.mach A) (σ, vs) m)
    (here : σ.tree i = some (Tree.node ⟨.inl op, arg⟩ κ)) : Move (σ, vs) m := by
  refine ⟨⟨i, _, here, σ.enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩, ?_⟩
  let a : (Atomic.asigV A).Act := ⟨op, (arg, vs.view i)⟩
  obtain ⟨O, hs⟩ := Option.ne_none_iff_exists'.1
    (show (Atomic.mach A).step a m ≠ none from fun no => ok (.base here no))
  have ne : O ≠ ∅ := fun e => Atomic.not_blocked a m (hs.trans (congrArg some e))
  obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.2 ne
  obtain ⟨B, ⟨⟨b, V⟩, n⟩, rfl, hd⟩ := Res.exists_rep_disjoint r (supp σ ∪ supp vs ∪ supp m)
  rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hd
  let t : ((Atomic.asig A).Ret op × RA.View A) × Mem A := ((b, V), n)
  have keep {s} (h : Disjoint B s) : Disjoint (B ∩ supp (𝔸 := A) t) s :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left h
  have act : (Atomic.mach A).ActStep a m (B ∩ supp (𝔸 := A) t) (b, V) n :=
    ⟨O, hs, (Res.mk_inter_supp B t).symm ▸ hr, Finset.inter_subset_right, keep hd.2⟩
  exact ⟨_, _, _, .base here act (keep hd.1.1) (keep hd.1.2)⟩

theorem Budget.progress (h : Budget c m k) :
    (k = 0 ∧ ∃ x, c.1.Done x) ∨ ((∃ i, c.1.Enabled i) ∧ ∃ B d n, RPoolStep (Atomic.mach A) c m B d n) := by
  have ok := h.not_fault
  obtain ⟨main, plan, kids, seen⟩ := h
  rename_i σ vs o D B uCost u
  cases plan with
  | alloc | unshare | free => exact .inr (base_move ok main)
  | ret =>
    have empty := Finset.subset_empty.1 kids.sub
    refine .inl ⟨by simp [empty], _, St.done_iff.2 ⟨main, ?_⟩⟩
    intro i t tree
    rcases kids.actor main tree with ⟨_, rfl⟩ | ⟨_, _, _, _, _, bad, _⟩ | rfl
    · exact .inl ⟨_, rfl⟩
    · cases bad
    · exact .inr ⟨_, rfl⟩
  | fork =>
    obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ ∪ supp vs ∪ supp m)
    simp only [Finset.mem_union, not_or] at fresh
    exact .inr ⟨⟨_, _, main, σ.enabledT_node (by intro e; cases e) (by intro e; cases e)
      (by intro e; cases e)⟩, _, _, _, .fork main fresh.1.1 fresh.1.2 fresh.2⟩
  | @join l _ a κ n live =>
    by_cases busy : a ∈ B
    · obtain ⟨_, _, _, here⟩ := kids.busy a busy
      exact .inr (base_move ok here)
    · have ready : σ.JoinReady a := St.joinReady_iff.2
        ⟨kids.mode a live, _, kids.ended a live busy, .inr ⟨_, rfl⟩⟩
      exact .inr ⟨⟨_, _, main, St.enabledT_join_iff.2 ready.not_joinWait⟩, _, _, _, .join main ready⟩

end SSA.CASWinners.Flip.Proofs
