module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Overwrites
import Silmaril.Proofs.SSA.RAMovingFrame.Write
import Silmaril.Proofs.SSA.RAMovingFrame.Frames
import Silmaril.Proofs.SSA.RAMovingFrame.Along
import Silmaril.Proofs.SSA.RAMovingFrame.Order

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {E : Env A (WStore A V)} {q q' : E.Q} {D N : Finset A}

private def Aligned (τ x : A) (E : Env A (WStore A V)) (c : Tree (raSig A V).R X)
    (h : WStore A V) (d : Tree (raSig A V).R X) (k : WStore A V) : Prop :=
  ¬ (raW A V).Faults c h ∧
    (∃ C, Tracks C h.val k.val ∧ ∀ q, Visible C (E.frame q).val) ∧
    (c = d ∨ (Overwrites τ x c d ∧ Appends h.val τ x ∧ ∀ q, SeesOld x h.val (E.frame q).val))

private def FramedStep (g : WStore A V) (c : Tree (raSig A V).R X) (h : WStore A V)
    (B : Finset A) (d : Tree (raSig A V).R X) (k : WStore A V) : Prop :=
  ∃ w u, Join h g w ∧ (raW A V).Step c w B d u ∧ Join k g u

private theorem putBack {g w : WStore A V} (s : (raW A V).Step c h ∅ d k)
    (j : Join h g w) : FramedStep g c h ∅ d k := by
  obtain ⟨a, κ, O, z, rfl, hs, hm, sub, av, dis, rfl⟩ := s
  obtain ⟨u, O', ju, hs', hm'⟩ := (raW_localAct a).move (by rw [hs]; exact Option.some_ne_none _)
    (join_emp h) hs hm sub (Finset.disjoint_empty_left _) dis (join_emp k) j
    (Finset.disjoint_empty_left _)
  exact ⟨w, u, j, ⟨a, κ, O', z, rfl, hs', hm', Finset.empty_subset _, av,
    Finset.disjoint_empty_left _, rfl⟩, ju⟩

private theorem advancePair {c' : Tree (raSig A V).R X}
    (p : Aligned τ x E c h d k) (s : FramedStep (E.frame q) c h B c' l) :
    ∃ d' m, Aligned τ x E c' l d' m ∧
      (FramedStep (E.frame q) d k B d' m ∨
        ∃ f u, FramedStep (E.frame q) d k ∅ f u ∧ FramedStep (E.frame q) f u B d' m) := by
  obtain ⟨safe, ⟨C, e, vis⟩, cmp⟩ := p
  obtain ⟨_, _, j, st, j'⟩ := s
  have common (eq : c = d) : ∃ m, Aligned τ x E c' l c' m ∧ FramedStep (E.frame q) d k B c' m := by
    obtain ⟨m, _, _, jm, sm, jm', em, sl⟩ := framed e safe (vis q) j st j'
    exact ⟨m, ⟨sl, ⟨C, em, vis⟩, .inl rfl⟩, _, _, jm, eq ▸ sm, jm'⟩
  rcases cmp with eq | ⟨rewrite, cur, old⟩
  · obtain ⟨m, p, s⟩ := common eq
    exact ⟨c', m, p, .inl s⟩
  rcases unfoldOverwrite rewrite with eq | ⟨v, b, f, d', sub, fs, rfl, rfl, tail⟩
  · obtain ⟨m, p, s⟩ := common eq
    exact ⟨c', m, p, .inl s⟩
  obtain ⟨_, jl, _, sl⟩ := raW_persInv.frame ⟨acts_true _, safe⟩ j st
  rw [join_cancel jl j'] at sl
  have alone := raW_persInv.step_alone ⟨acts_true _, safe⟩ j st j'
  obtain ⟨rfl, eq, out⟩ := write_inv alone
  obtain ⟨cur', old'⟩ := appends_step cur alone
  obtain ⟨F, m, m', first, second, e', vf⟩ := expand_related e fs cur sub out
  obtain ⟨_, jk, _⟩ := tracks_join e (vis q) j
  obtain ⟨w, u, j₀, s₀, j₁⟩ := putBack first jk
  exact ⟨d', m', ⟨sl, ⟨F, e', fun q => vf _ (old q) (vis q)⟩,
    .inr ⟨eq.symm ▸ tail, cur'.appends, fun q => old' _ (old q)⟩⟩,
    .inr ⟨_, m, ⟨w, u, j₀, s₀, j₁⟩, putBack second j₁⟩⟩

private theorem replayRuns {c' : Tree (raSig A V).R X} (r : (raW A V).ARuns E D c h q B N c' l q')
    (p : Aligned τ x E c h d k) :
    ∃ d' m, (raW A V).ARuns E D d k q B N d' m q' ∧ Aligned τ x E c' l d' m := by
  induction r generalizing k d with
  | refl => exact ⟨d, k, .refl .., p⟩
  | move mv j dis dh _ ih =>
    obtain ⟨C, e, vis⟩ := p.2.1
    obtain ⟨_, jk, _⟩ := tracks_join e (vis _) j
    obtain ⟨_, _, r, p'⟩ := ih p
    exact ⟨_, _, .move mv jk dis (dh.mono_right (names e)) r, p'⟩
  | step j st j' dis _ ih =>
    obtain ⟨_, _, p', run⟩ := advancePair p ⟨_, _, j, st, j'⟩
    obtain ⟨_, _, r, p''⟩ := ih p'
    rcases run with ⟨_, _, j, s, k⟩ | ⟨_, _, ⟨_, _, j, s, k⟩, _, _, j₁, t, l⟩
    · exact ⟨_, _, .step j s k dis r, p''⟩
    refine ⟨_, _, ?_, p''⟩
    have last := ARuns.step j₁ t l dis r
    simpa using ARuns.step j s k (Finset.disjoint_empty_left _) (by rwa [Finset.union_empty])

private theorem atLeaf (p : Aligned τ x E c h d k)
    (leaf : ∀ a κ, c ≠ Tree.node a κ) : c = d := by
  rcases p.2.2 with eq | ⟨o, _⟩
  · exact eq
  rcases unfoldOverwrite o with eq | ⟨_, _, _, _, _, _, eq, _⟩
  · exact eq
  exact (leaf _ _ eq).elim

private theorem replayDiv (r : (raW A V).ADiv E D c h q) (p : Aligned τ x E c h d k) :
    (raW A V).ADiv E D d k q := by
  let I := fun D (d : Tree (raSig A V).R X) k q =>
    ∃ c h, Aligned τ x E c h d k ∧ (raW A V).ADiv E D c h q
  let J := fun D d k q => I D d k q ∨
    ∃ B f m, FramedStep (E.frame q) d k B f m ∧ Disjoint B D ∧ I (D ∪ B) f m q
  refine ADiv.coind J (.inl ⟨c, h, p, r⟩) ?_
  rintro D d k q (⟨c, h, p, dv⟩ | ⟨B, f, m, ⟨w, u, j, s, j'⟩, dis, next⟩)
  · rcases dv.unfold with rfl | ⟨_, B, _, _, _, j, s, j', dis, dv'⟩
    · exact .inl (atLeaf p (fun _ _ => Tree.bot_ne_node _ _)).symm
    obtain ⟨f, m, p', run⟩ := advancePair p ⟨_, _, j, s, j'⟩
    have next : I (D ∪ B) f m q := ⟨_, _, p', dv'⟩
    rcases run with ⟨w, u, j, s, k⟩ | ⟨t, l, ⟨w, u, j, s, k⟩, rest⟩
    · exact .inr ⟨w, B, f, u, m, j, s, k, dis, .inl next⟩
    refine .inr ⟨w, ∅, t, u, l, j, s, k, Finset.disjoint_empty_left _, ?_⟩
    rw [Finset.union_empty]
    exact .inr ⟨B, f, m, rest, dis, next⟩
  · exact .inr ⟨w, B, f, u, m, j, s, j', dis, .inl next⟩

private theorem replayMarked (r : (raW A V).AInfs E D c h q) (p : Aligned τ x E c h d k) :
    (raW A V).AInfs E D d k q := by
  refine AInfs.coind (fun D d k q => ∃ c h, Aligned τ x E c h d k ∧ (raW A V).AInfs E D c h q)
    ⟨c, h, p, r⟩ ?_
  rintro D d k q ⟨c, h, p, r⟩
  obtain ⟨B, N, _, _, q', N', q'', _, prefixRun, move, j, dis, dh, inf⟩ := r.unfold
  obtain ⟨f, m, r', p'⟩ := replayRuns prefixRun p
  obtain ⟨C, e, vis⟩ := p'.2.1
  obtain ⟨u, jm, _⟩ := tracks_join e (vis _) j
  exact ⟨B, N, f, m, q', N', q'', u, r', move, jm, dis, dh.mono_right (names e), _, _, p', inf⟩

/-- Finite or infinite overwrite elimination in any moving environment that
refers only to original timestamps. No equivariance of the environment. -/
theorem overwrites_along (p : Overwrites τ x c d) (cur : Appends h.val τ x)
    (safe : ¬ (raW A V).Faults c h) (old : ∀ q, SeesOld x h.val (E.frame q).val) :
    AlongReplay E c h d h := by
  have start : Aligned τ x E c h d h := ⟨safe,
    ⟨_, tracks_refl (fun _ => False) h.val, fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => id⟩⟩,
    .inr ⟨p, cur, old⟩⟩
  constructor
  · intro D q B N z l q' ex
    obtain ⟨f, m, run, last⟩ := replayRuns ex.runs start
    have eq := atLeaf last (fun _ _ => Tree.ret_ne_node _ _ _)
    obtain ⟨C, e, v⟩ := last.2.1
    exact ⟨C, m, run.exits eq.symm, e, v⟩
  · intro D q q' cov
    obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp cov
    obtain ⟨_, _, r', _⟩ := replayRuns r start
    exact r'.covers
  · intro D q q' dv
    obtain ⟨_, _, _, _, r, t⟩ := aDivAt_iff.mp dv
    obtain ⟨_, _, r', p'⟩ := replayRuns r start
    exact r'.divAt (replayDiv t p')
  · exact fun inf => replayMarked inf start

omit [Infinite A] in
/-- Initial compatibility implies the frame only refers to old messages of x.
This criterion also applies pointwise to a changing environment. -/
theorem join_seesOld (cur : AtLast h.val τ x) (j : Join h k l) : SeesOld x h.val k.val := by
  obtain ⟨U, H, _, key, _⟩ := cur
  have hj : Join h.val k.val l.val := j
  exact ⟨Store.join_none hj (by rw [key]; exact Option.some_ne_none _),
    fun y c U K kc v kh => l.wf y c U (Store.join_val (join_comm hj) kc) v x K (Store.join_val hj kh)⟩

end Silmaril.Proofs.SSA.RAMovingFrame
