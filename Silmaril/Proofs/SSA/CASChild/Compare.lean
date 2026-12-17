module

public import Silmaril.Proofs.SSA.CASChild.Replay

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Siblings run against the *evolving* outer memory. The second
choice stays pending until the first has completed. Private steps
decrease the well-founded isolation proof; sibling steps need not. -/

variable {i : Thr A} {H B : Finset A} {s : Cfg A Y} {c d : Cfg A X}
  {K : Y → Flip.Program A X} {m n p : Mem A} {t u : Flip.Program A Y}
  {V : RA.View A} {f : Bit → Y}

private structure Pending (i : Thr A) (H B : Finset A) (K : Y → Flip.Program A X)
    (s : Cfg A Y) (p : Mem A) (t : Flip.Program A Y) (V : RA.View A)
    (c : Cfg A X) (m : Mem A) (d : Cfg A X) (n : Mem A) : Prop where
  group : Group i H K s c d
  split : Join p n m
  tree : d.1.tree i = some (Tree.bind t K)
  view : d.2.view i = V
  fresh : Disjoint B (supp (𝔸 := A) (d, n))
  safe : ¬ RPoolFaults (Atomic.mach A) d n

private def Clean (f : Bit → Y) (B : Finset A) (V : RA.View A) (s : Cfg A Y) (p : Mem A) :=
  ∀ C y W q, RPoolExitsV (Atomic.mach A) s p C y W q →
    q = emp ∧ CASContinuation.ViewEq (B ∪ C) W V ∧ ∃ b, y = f b

omit [DecidableEq A] [Infinite A] [Nominal A X] in
theorem head_ne_bot {t : Flip.Program A X} (h : Flip.Head t) : t ≠ ⊥ := by
  cases h <;> exact Ne.symm (Tree.bot_ne_node _ _)

private theorem compare (target : Prefix f t) (hk : Binds K) (iso : Flip.Isolated s p)
    (sub : H ⊆ B) (clean : Clean f B V s p) (link : Pending i H B K s p t V c m d n) :
    Le c m d n := by
  induction iso generalizing H B c m d n with
  | @ret W y p =>
    have done : (St.init (Tree.ret y) : CASChild.Pool A Y).Done y :=
      St.done_iff.mpr ⟨St.tree_init_main (Tree.finSupp_ret y), by
        intro j t tr
        have mem := St.mem_threads.mpr ⟨_, tr⟩
        rw [St.threads_init, Finset.mem_singleton] at mem
        rw [mem, St.tree_init_main (Tree.finSupp_ret y)] at tr
        exact .inl ⟨_, (Option.some.inj tr).symm⟩⟩
    obtain ⟨rfl, eq, b, rfl⟩ := clean ∅ y W p (.done done)
    rw [Finset.union_empty, ← link.view] at eq
    have restore := join_func link.split (join_comm (join_emp n))
    subst m
    exact le_trans (link.group.finish (St.mem_threads.mpr ⟨_, link.tree⟩) sub link.fresh eq).1
      (target.intro_choice b hk link.tree n)
  | @more σ vs p hd en ok next ih =>
    let s := (σ, vs)
    have wait : Wait (Pending i H B K s p t V)
        (fun d n => (supp (𝔸 := A) (d, n) ∪ B) ∪ supp (𝔸 := A) (s, p)) := by
      constructor
      · exact fun r => r.group.core.live hd ok en
      · intro c m d n j r tr
        by_cases own : Inside i H j
        · exact (head_ne_bot (r.group.core.head hd j _ own tr) rfl).elim
        · exact (r.group.peers.tree j own).symm.trans tr
      · intro c m d n C e q r step fr
        rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at fr
        obtain ⟨⟨fresh, avoid⟩, localNames⟩ := fr
        have hidden : Disjoint H (supp d.1) := by
          have h := r.fresh.mono_left sub
          rw [supp_prod, supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right] at h
          exact h.1.1
        let g := r.group
        rcases split_step ⟨g.peers, Still.refl .., Still.refl ..⟩ r.split r.safe
          (St.mem_threads.mpr ⟨_, r.tree⟩) (g.core.head hd) (g.core.busy hd (.more hd en ok next))
          hidden step (avoid.mono_right sub) fresh with own | ⟨d', n', hs, split, pair⟩
        · obtain ⟨s', p', H', hh, st, split, group⟩ :=
            g.back hk hd ok r.split own step.disjoint_st localNames
          have hist : Clean f (B ∪ C) V s' p' := by
            intro D y W q run
            rw [Finset.union_assoc]
            exact clean _ y W q (.step st run)
          have sub' : H' ⊆ B ∪ C := hh.trans (Finset.union_subset Finset.subset_union_right
            (sub.trans Finset.subset_union_left))
          exact .inl (Reply.stutter (ih _ _ _ st sub' hist
            ⟨group, split, r.tree, r.view, Finset.disjoint_union_left.mpr ⟨r.fresh, fresh⟩, r.safe⟩) fresh)
        · exact .inr ⟨d', n', hs, ⟨g.core.still pair.left, pair.pair⟩, split,
            (pair.right.tree i (.inl rfl)).trans r.tree, (pair.right.view i (.inl rfl)).trans r.view,
            fresh_step hs r.fresh avoid.symm, safe_next r.safe hs⟩
    exact wait.le link

theorem Prefix.le (src : Prefix f u) (tgt : Prefix f t) (hk : Binds K)
    (left : c.1.tree i = some (Tree.bind u K)) (right : d.1.tree i = some (Tree.bind t K))
    (peers : Peers i ∅ c d) (view : d.2.view i = c.2.view i) (nf : ¬ RPoolFaults (Atomic.mach A) d m) :
    Le c m d m := by
  refine compare tgt hk (src.iso (c.2.view i)) (Finset.Subset.refl ∅) ?_
    ⟨⟨Socket.initial left src.supported, peers⟩, join_comm (join_emp m), right, view,
      Finset.disjoint_empty_left _, nf⟩
  intro C y W q run
  rw [Finset.empty_union]
  exact src.clean run

theorem cas {out : Val A → Y} (he : ∀ (π : FinPerm A) x, π • out x = out (π • x)) :
    Prefix (fun b => out (toNum b)) (Flip.program out) := by
  have hs := Flip.supported he
  refine ⟨hs, fun V => Flip.isolated hs V emp, ?_, ?_, ?_⟩
  · intro π b; rw [he]; cases b <;> rfl
  · intro V b
    apply (Flip.exits_iff hs).mpr
    cases b <;> first | exact .inl rfl | exact .inr rfl
  · intro V B y W n run
    obtain ⟨eq, _, _, _, a, ha, t, _, rfl⟩ := Flip.clean hs run
    refine ⟨eq, fun x hx => RA.View.set_ts_ne V t (fun e => hx (e ▸ ha)), ?_⟩
    rcases (Flip.exits_iff hs).mp ⟨_, _, _, run⟩ with h | h
    · exact ⟨.inl .unit, h⟩
    · exact ⟨.inr .unit, h⟩

theorem primitive (fixed : ∀ (π : FinPerm A) b, π • f b = f b) : Prefix f (toss (A := A) f) := by
  have hs := toss_supported fixed
  refine ⟨hs, fun V => toss_isolated hs V emp, fixed, ?_, ?_⟩
  · exact fun V b => ⟨∅, V, emp, (toss_exits hs).mpr ⟨rfl, rfl, rfl, b, rfl⟩⟩
  · intro _ _ _ _ _ run
    obtain ⟨_, rfl, rfl, h⟩ := (toss_exits hs).mp run
    exact ⟨rfl, fun _ _ => rfl, h⟩

end
end SSA.CASChild.Proofs
