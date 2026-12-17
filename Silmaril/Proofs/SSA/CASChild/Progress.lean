module

public import Silmaril.Proofs.SSA.CASChild.Socket

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

variable {s u : Cfg A Y} {c : Cfg A X} {i j : Thr A} {a : A} {m n : Mem A}
    {K : Y → Flip.Program A X} {H B : Finset A} {t : Flip.Program A Y}

abbrev Heads (s : Cfg A Y) := ∀ j t, s.1.tree j = some t → Flip.Head t

private theorem advance (hd : Heads s) (en : ∃ j, s.1.Enabled j)
    (ok : ¬ RPoolFault (Atomic.mach A) s m) : ∃ B u n, RPoolStep (Atomic.mach A) s m B u n := by
  obtain ⟨σ, vs⟩ := s
  obtain ⟨i, t, here, on⟩ := en
  cases hd _ _ here with
  | stop => exact (on.1 (.inr ⟨_, rfl⟩)).elim
  | join =>
    obtain ⟨kid, hh⟩ := Classical.byContradiction (fun bad => ok (.join here bad))
    have done : Ended kid.val := Classical.byContradiction fun busy =>
      St.enabledT_join_iff.mp on ⟨kid, hh, busy⟩
    exact ⟨_, _, _, .join here ⟨kid, hh, done⟩⟩
  | fork =>
    obtain ⟨a, f⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ ∪ supp vs ∪ supp m)
    simp only [Finset.mem_union, not_or] at f
    exact ⟨_, _, _, .fork here f.1.1 f.1.2 f.2⟩
  | @act op arg _ =>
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

private theorem stop_next {κ} (tr : s.1.tree Thr.main = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ))
    (st : RPoolStep (Atomic.mach A) s m B u n) :
    u.1.tree Thr.main = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) := by
  obtain ⟨σ, vs⟩ := s
  cases st
  all_goals
    have here := ‹σ.tree _ = _›
    have ne : Thr.main ≠ ‹Thr A› := by
      intro e
      rw [← e] at here
      have kind := congrArg ActSig.Act.kind (Tree.node_act_inj (Option.some.inj (tr.symm.trans here)))
      cases kind
    try first | rw [St.tree_addThr_of_ne Sum.inr_ne_inl] | rw [St.tree_dropThr_of_ne Sum.inr_ne_inl] |
      rw [St.tree_detach] | rw [St.tree_setLock] | rw [St.tree_dropLock]
    rw [St.tree_setTree_of_ne ne]
    exact tr

private theorem no_stop (iso : Flip.Isolated s m) {κ}
    (tr : s.1.tree Thr.main = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)) : False := by
  induction iso with
  | ret =>
    rw [St.tree_init_main (Tree.finSupp_ret _)] at tr
    exact Tree.ret_ne_node _ _ _ (Option.some.inj tr)
  | more hd en ok _ ih =>
    obtain ⟨B, u, n, st⟩ := advance hd en ok
    exact ih _ _ _ st (stop_next tr st)

namespace Socket
variable (h : Socket i H K s c) (hd : Heads s)

omit [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] in
private theorem ended (ht : Flip.Head t) : Ended (Tree.bind t K) ↔ Ended t := by
  cases ht <;> rw [Tree.bind_node, ended_node_iff, ended_node_iff]

include h hd
omit [Infinite A] in
theorem head (j) (r) (p : Inside i H j) (tr : c.1.tree j = some r) : Flip.Head r := by
  obtain ⟨k, q, rfl⟩ := slot_inv p
  obtain ⟨t, here, rfl⟩ := h.back q tr
  cases hd _ _ here <;> rw [Tree.bind_node] <;> constructor

theorem busy (iso : Flip.Isolated s m) (r) (tr : c.1.tree i = some r) : ¬ Ended r := by
  obtain ⟨t, here, rfl⟩ := h.back (j := Thr.main) trivial tr
  intro bad
  rcases (ended (hd _ _ here)).mp bad with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have p := hd _ _ here
    generalize eq : Tree.ret _ = t at p
    cases p <;> exact Tree.ret_ne_node _ _ _ eq
  · exact no_stop iso here

omit [Infinite A] in
theorem ready (p : a ∈ H) : c.1.JoinReady a ↔ s.1.JoinReady a := by
  rw [St.joinReady_iff, St.joinReady_iff, h.mode _ p]
  constructor
  · rintro ⟨mode, _, tree, done⟩
    obtain ⟨_, tr, rfl⟩ := h.back (j := .inl a) p tree
    exact ⟨mode, _, tr, (ended (hd _ _ tr)).mp done⟩
  · rintro ⟨mode, _, tr, done⟩
    exact ⟨mode, _, h.get tr, (ended (hd _ _ tr)).mpr done⟩

omit hd in
theorem owned {κ} (tr : s.1.tree j = some (Tree.node ⟨.inr .join, a⟩ κ))
    (nf : ¬ RPoolFault (Atomic.mach A) s m) : a ∈ H := by
  have ok : s.1.Joinable a := Classical.byContradiction fun bad => nf (.join tr bad)
  exact h.covered (.inl a) (St.inl_mem_threads.mpr ((s.1.thr.hdom a).mpr
    fun e => Option.some_ne_none _ (ok.choose_spec.symm.trans e)))

theorem live (nf : ¬ RPoolFault (Atomic.mach A) s m) (en : ∃ j, s.1.Enabled j) :
    ∃ k, c.1.Enabled k := by
  obtain ⟨j, t, tr, ok⟩ := en
  refine ⟨slot i j, _, h.get tr, ?_⟩
  cases hd j t tr with
  | act => rw [Tree.bind_node]; exact c.1.enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  | fork =>
    rw [Tree.bind_node]
    exact c.1.enabledT_node (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  | stop => exact (ok.1 (.inr ⟨_, rfl⟩)).elim
  | @join a _ =>
    erw [Tree.bind_node, St.enabledT_join_iff]
    intro wait
    have p := h.owned tr nf
    obtain ⟨mode, _, tree, busy⟩ := St.joinWait_iff.mp wait
    obtain ⟨_, here, rfl⟩ := h.back (j := .inl (show A from a)) p tree
    exact (St.enabledT_join_iff.mp ok) (St.joinWait_iff.mpr
      ⟨(h.mode _ p).symm.trans mode, _, here, fun done => busy ((ended (hd _ _ here)).mpr done)⟩)

end Socket

end
end SSA.CASChild.Proofs
