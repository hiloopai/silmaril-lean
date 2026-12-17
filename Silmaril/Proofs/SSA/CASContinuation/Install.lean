module

public import Silmaril.SSA.CASContinuation.Bind.Defs
public import Silmaril.Proofs.SSA.CASContinuation.Names

/-! Relate a prefix pool to the source pool with a continuation
installed. The result types may differ. Fork distributes the bind to
both branches. Stop has no replies and never invokes the continuation. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice CASWinners
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {D : Finset A} {K : Y → Code A X} {σ : St A (Atomic.asig A) Y} {τ : CASChoice.Pool A X}
  {t : Flip.Program A Y} {i : Thr A} {a : A}

noncomputable abbrev ins (K : Y → Code A X) (t : Flip.Program A Y) := Tree.bind (embed t) K

theorem ins_support (h : Captures D K) (ht : HasSupp t) : HasSupp (ins K t) := by
  obtain ⟨F, hs⟩ := ht
  refine ⟨D ∪ F, fun π fix => ?_⟩
  have e : π • embed t = embed t :=
    Tree.relabel₀_supports hs π fun a ha => fix a (Finset.mem_union_right _ ha)
  have f := h π fun a ha => fix a (Finset.mem_union_left _ ha)
  rw [ins, Tree.smul_bind, e]
  simp only [f, smul_inv_smul]

omit [Nominal A X] [Nominal A Y] in
theorem ins_ret (y : Y) : ins K (Tree.ret y) = K y :=
  (congrArg (Tree.bind · K) (Tree.relabel₀_ret (incl A) ghostIncl_retBij y)).trans (Tree.ret_bind ..)

omit [Nominal A X] [Nominal A Y] in
theorem ins_act (k : (Atomic.asig A).Kind) (v : (Atomic.asig A).Arg k)
    (r : (thrSig A (Atomic.asig A)).R ⟨.inl k, v⟩ → Flip.Program A Y) :
    ins K (Tree.node ⟨.inl k, v⟩ r) = Tree.node (⟨.inl (.inl k), v⟩ : (thrSig A (SigW A)).Act) (fun b => ins K (r b)) :=
  (congrArg (Tree.bind · K) (Tree.relabel₀_act (incl A) ghostIncl_retBij k v r)).trans (Tree.bind_node ..)

omit [Nominal A X] [Nominal A Y] in
theorem ins_thr (k : ThrKind) (v : ThrKind.Arg A k) (r : (thrSig A (Atomic.asig A)).R ⟨.inr k, v⟩ → Flip.Program A Y) :
    ins K (Tree.node ⟨.inr k, v⟩ r) = Tree.node (⟨.inr k, v⟩ : (thrSig A (SigW A)).Act) (fun b => ins K (r b)) :=
  (congrArg (Tree.bind · K) (Tree.relabel₀_thr (incl A) ghostIncl_retBij k v r)).trans (Tree.bind_node ..)

structure Installed (K : Y → Code A X) (σ : St A (Atomic.asig A) Y) (τ : CASChoice.Pool A X) : Prop where
  tree : ∀ i, τ.tree i = (σ.tree i).map (ins K)
  mode : ∀ a, τ.mode a = σ.mode a
  locks : τ.lk = σ.lk

namespace Installed

theorem get (h : Installed K σ τ) (tr : σ.tree i = some t) : τ.tree i = some (ins K t) := by
  rw [h.tree, tr, Option.map_some]

theorem back (h : Installed K σ τ) {u : Code A X} (tr : τ.tree i = some u) :
    ∃ t, σ.tree i = some t ∧ ins K t = u := by
  rw [h.tree, Option.map_eq_some_iff] at tr
  exact tr

theorem initial (hk : Captures D K) (ht : HasSupp t) :
    Installed K (St.init t) (St.init (ins K t)) where
  tree i := by
    cases i with
    | inl a => rfl
    | inr _ =>
      change (St.init _).tree Thr.main = ((St.init _).tree Thr.main).map _
      rw [St.tree_init_main ht, St.tree_init_main (ins_support hk ht), Option.map_some]
  mode _ := rfl
  locks := rfl

theorem finish {y : Y} (h : Installed K (St.init (Tree.ret y)) τ) : τ = St.init (K y) := by
  have tr := h.get (St.tree_init_main (Tree.finSupp_ret y))
  rw [ins_ret] at tr
  have dom : τ.thr = FMap.empty := by
    refine FMap.ext_val (funext fun a => FMap.val_eq_none fun ha => ?_)
    obtain ⟨_, tree⟩ := St.mem_threads.mp (St.inl_mem_threads.mpr ha)
    obtain ⟨t, bad, _⟩ := h.back tree
    cases bad
  exact Prod.ext (Subtype.ext (Option.some.inj (tr.trans (St.tree_init_main (St.hasSupp_tree tr)).symm)))
    (Prod.ext dom h.locks)

theorem put (h : Installed K σ τ) (hk : Captures D K) (ht : HasSupp t)
    (hi : i ∈ σ.threads) : Installed K (σ.setTree i t) (τ.setTree i (ins K t)) where
  tree j := by
    by_cases eq : j = i
    · subst j
      obtain ⟨_, here⟩ := St.mem_threads.mp hi
      rw [St.tree_setTree_self hi ht,
        St.tree_setTree_self (St.mem_threads.mpr ⟨_, h.get here⟩) (ins_support hk ht), Option.map_some]
    · rw [St.tree_setTree_of_ne eq, St.tree_setTree_of_ne eq, h.tree]
  mode a := by rw [St.mode_setTree, St.mode_setTree, h.mode]
  locks := by rw [St.lk_setTree, St.lk_setTree, h.locks]

theorem add (h : Installed K σ τ) (hk : Captures D K) (ht : HasSupp t) (a : A) :
    Installed K (σ.addThr a t) (τ.addThr a (ins K t)) where
  tree i := by
    by_cases eq : i = .inl a
    · subst i
      rw [St.tree_addThr_self _ _ ht, St.tree_addThr_self _ _ (ins_support hk ht), Option.map_some]
    · rw [St.tree_addThr_of_ne eq, St.tree_addThr_of_ne eq, h.tree]
  mode b := by
    by_cases eq : b = a
    · subst b; rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne eq, St.mode_addThr_of_ne eq, h.mode]
  locks := by rw [St.lk_addThr, St.lk_addThr, h.locks]

theorem drop (h : Installed K σ τ) (a : A) : Installed K (σ.dropThr a) (τ.dropThr a) where
  tree i := by
    by_cases eq : i = .inl a
    · subst i; rw [St.tree_dropThr_self, St.tree_dropThr_self, Option.map_none]
    · rw [St.tree_dropThr_of_ne eq, St.tree_dropThr_of_ne eq, h.tree]
  mode b := by
    by_cases eq : b = a
    · subst b; rw [St.mode_dropThr_self, St.mode_dropThr_self]
    · rw [St.mode_dropThr_of_ne eq, St.mode_dropThr_of_ne eq, h.mode]
  locks := by rw [St.lk_dropThr, St.lk_dropThr, h.locks]

abbrev Heads (σ : St A (Atomic.asig A) Y) := ∀ i t, σ.tree i = some t → Flip.Head t

omit [Nominal A X] [Nominal A Y] in
private theorem ended (head : Flip.Head t) : Ended (ins K t) ↔ Ended t := by
  cases head
  · erw [ins_act, ended_node_iff, ended_node_iff]
    exact ⟨fun e => (Sum.inl_ne_inr e).elim, fun e => (Sum.inl_ne_inr e).elim⟩
  all_goals erw [ins_thr, ended_node_iff, ended_node_iff]
  all_goals exact ⟨fun e => congrArg Sum.inr (Sum.inr.inj e), fun e => congrArg Sum.inr (Sum.inr.inj e)⟩

theorem ready (h : Installed K σ τ) (heads : Heads σ) : τ.JoinReady a ↔ σ.JoinReady a := by
  rw [St.joinReady_iff, St.joinReady_iff, h.mode]
  constructor
  · rintro ⟨mode, _, tree, done⟩
    obtain ⟨_, tr, rfl⟩ := h.back tree
    exact ⟨mode, _, tr, (ended (heads _ _ tr)).mp done⟩
  · rintro ⟨mode, _, tr, done⟩
    exact ⟨mode, _, h.get tr, (ended (heads _ _ tr)).mpr done⟩

theorem enabled (h : Installed K σ τ) (heads : Heads σ) (en : σ.Enabled i) : τ.Enabled i := by
  obtain ⟨t, tr, ok⟩ := en
  refine ⟨_, h.get tr, ?_⟩
  cases heads i t tr with
  | act => erw [ins_act]; exact τ.enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  | fork =>
    erw [ins_thr]
    exact τ.enabledT_node (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  | stop => exact (ok.1 (.inr ⟨_, rfl⟩)).elim
  | join =>
    erw [ins_thr, St.enabledT_join_iff]
    intro wait
    obtain ⟨mode, _, tree, busy⟩ := St.joinWait_iff.mp wait
    obtain ⟨_, here, rfl⟩ := h.back tree
    exact (St.enabledT_join_iff.mp ok) (St.joinWait_iff.mpr
      ⟨(h.mode _).symm.trans mode, _, here, fun done => busy ((ended (heads _ _ here)).mpr done)⟩)

end Installed
end SSA.CASContinuation.Proofs
