module

public import Silmaril.Proofs.SSA.CASChild.Compare

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! An enclosing fork transfers the distinguished slot to its child.
The two parents then become ordinary interfering siblings. -/

variable {i : Thr A} {t u : Flip.Program A X} {c d : Cfg A X} {m : Mem A}
  {κ μ : Thr A → Flip.Program A X}

structure Placed (i : Thr A) (t u : Flip.Program A X) (c d : Cfg A X) : Prop where
  left : c.1.tree i = some t
  right : d.1.tree i = some u
  peers : Peers i ∅ c d
  view : c.2.view i = d.2.view i

omit [Infinite A] in
theorem Placed.symm (h : Placed i t u c d) : Placed i u t d c :=
  ⟨h.right, h.left, h.peers.symm, h.view.symm⟩

omit [DecidableEq A] [Infinite A] in
theorem own {j : Thr A} (p : Inside i ∅ j) : j = i :=
  p.resolve_right (fun ⟨_, h, _⟩ => Finset.notMem_empty _ h)

omit [Infinite A] in
theorem Placed.views (h : Placed i t u c d) : c.2.Same d.2 := by
  refine ⟨fun j => ?_, h.peers.lock⟩
  by_cases e : j = i
  · subst j; exact h.view
  · exact h.peers.view j (mt own e)

omit [Infinite A] in
theorem Placed.put (σ : CASChild.Pool A X) (v : Views A) (hi : i ∈ σ.threads)
    (ht : HasSupp t) (hu : HasSupp u) :
    Placed i t u (σ.setTree i t, v) (σ.setTree i u, v) := by
  refine ⟨St.tree_setTree_self hi ht, St.tree_setTree_self hi hu,
    ⟨?_, fun _ _ => rfl, ?_, ?_, fun _ => rfl⟩, rfl⟩
  · intro j p
    have e : j ≠ i := fun eq => p (.inl eq)
    rw [St.tree_setTree_of_ne e, St.tree_setTree_of_ne e]
  · exact fun a _ => by rw [St.mode_setTree, St.mode_setTree]
  · rw [St.lk_setTree, St.lk_setTree]

def AtSlot (t u : Flip.Program A X) : Prop :=
  ∀ {i c d m}, Placed i t u c d → ¬ RPoolFaults (Atomic.mach A) d m → Le c m d m

theorem at_choice {K : Y → Flip.Program A X} {t u : Flip.Program A Y} {f : Bit → Y}
    (a : Prefix f t) (b : Prefix f u) (hk : Binds K) :
    AtSlot (Tree.bind t K) (Tree.bind u K) :=
  fun h nf => a.le b hk h.left h.right h.peers h.view.symm nf

abbrev spawn (κ : Thr A → Flip.Program A X) : Flip.Program A X :=
  Tree.node ⟨.inr .fork, PUnit.unit⟩ κ

abbrev after (c : Cfg A X) (i : Thr A) (κ : Thr A → Flip.Program A X) (a : A) : Cfg A X :=
  ((c.1.setTree i (κ (.inl a))).addThr a (κ (.inr .unit)), c.2.setView (.inl a) (c.2.view i))

theorem Placed.fork (h : Placed i (spawn κ) (spawn μ) c d) (a : A)
    (same : κ (.inl a) = μ (.inl a)) :
    Placed (.inl a) (κ Thr.main) (μ Thr.main) (after c i κ a) (after d i μ a) := by
  have hl := St.hasSupp_tree h.left
  have hr := St.hasSupp_tree h.right
  have vs := h.views.fork i a
  refine ⟨St.tree_addThr_self _ _ (hasSupp_sub hl _), St.tree_addThr_self _ _ (hasSupp_sub hr _),
    ⟨?_, fun j _ => vs.1 j, ?_, ?_, vs.2⟩, vs.1 _⟩
  · intro j out
    have ne : j ≠ Sum.inl a := fun e => out (.inl e)
    rw [St.tree_addThr_of_ne ne, St.tree_addThr_of_ne ne]
    by_cases eq : j = i
    · subst j
      erw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, h.left⟩) (hasSupp_sub hl _),
        St.tree_setTree_self (St.mem_threads.mpr ⟨_, h.right⟩) (hasSupp_sub hr _), same]
    · rw [St.tree_setTree_of_ne eq, St.tree_setTree_of_ne eq, h.peers.tree j (mt own eq)]
  · intro b hb
    by_cases e : b = a
    · subst b; rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne e, St.mode_addThr_of_ne e, St.mode_setTree, St.mode_setTree, h.peers.mode b hb]
  · rw [St.lk_addThr, St.lk_addThr, St.lk_setTree, St.lk_setTree, h.peers.locks]

theorem fork (parent : ∀ a, κ (.inl a) = μ (.inl a)) (child : AtSlot (κ Thr.main) (μ Thr.main)) :
    AtSlot (spawn κ) (spawn μ) := by
  intro i c d m pos nf
  let R := fun c m d n => Placed i (spawn κ) (spawn μ) c d ∧ m = n ∧ ¬ RPoolFaults (Atomic.mach A) d n
  have w : Wait R (fun d n => supp (𝔸 := A) (d, n)) := by
    constructor
    · intro c _ _ _ r
      exact ⟨i, _, r.1.left, c.1.enabledT_node (by intro e; cases e) (by intro e; cases e)
        (by intro e; cases e)⟩
    · intro c _ _ _ j h bot
      by_cases eq : j = i
      · subst j; exact (Tree.bot_ne_node _ _ (Option.some.inj (bot.symm.trans h.1.left))).elim
      · exact (h.1.peers.tree _ (mt own eq)).symm.trans bot
    · rintro c m d _ B u p ⟨r, rfl, nf⟩ st fr
      have hd : ∀ j t, Inside i ∅ j → c.1.tree j = some t → Flip.Head t := by
        intro j t q tree
        rw [own q, r.left, Option.some.injEq] at tree
        exact tree ▸ .fork
      have busy : ∀ t, c.1.tree i = some t → ¬ Ended t := by
        intro t eq
        rw [r.left, Option.some.injEq] at eq
        subst t
        erw [ended_node_iff]
        intro e
        cases e
      rcases split_step ⟨r.peers, Still.refl .., Still.refl ..⟩ (join_comm (join_emp m)) nf
        (St.mem_threads.mpr ⟨_, r.right⟩) hd busy (Finset.disjoint_empty_left _) st
        (Finset.disjoint_empty_right _) fr with here | ⟨d', n', hs, split, pair⟩
      · left
        cases here
        all_goals
          have id := own ‹Inside i ∅ _›
          subst_vars
          have eq := Option.some.inj (r.left.symm.trans ‹c.1.tree _ = _›)
          have kind := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
          cases kind
        cases Tree.node_inj eq
        rw [supp_prod, supp_prod, Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_union,
          not_or, not_or] at fr
        have step : RPoolStep (Atomic.mach A) d m {_} (after d _ μ _) m :=
          .fork r.right fr.1.1 fr.1.2 fr.2
        exact Reply.matchStep step (child (r.fork _ (parent _)) (safe_next nf step))
      · exact .inr ⟨_, _, hs, ⟨(pair.left.tree i (.inl rfl)).trans r.left,
          (pair.right.tree i (.inl rfl)).trans r.right, pair.pair,
          (pair.left.view i (.inl rfl)).trans (r.view.trans (pair.right.view i (.inl rfl)).symm)⟩,
          join_func split (join_comm (join_emp n')), safe_next nf hs⟩
  exact w.le ⟨pos, rfl, nf⟩

end
end SSA.CASChild.Proofs
