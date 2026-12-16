module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Overwrites
import Silmaril.Proofs.SSA.RAMovingFrame.Write
import Silmaril.Proofs.SSA.RAMovingFrame.Replay
import Silmaril.Proofs.SSA.RAMovingFrame.Order

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {C : Clock A}

private theorem repeatExits {z : X} (r : (raW A V).Exits c h B z l)
    (p : Overwrites τ x c d) (cur : Appends h.val τ x) (e : Tracks C h.val k.val) :
    ∃ F m, (raW A V).Exits d k B z m ∧ Tracks F l.val m.val := by
  induction r generalizing d k C with
  | ret =>
    rcases unfoldOverwrite p with rfl | ⟨_, _, _, _, _, _, eq, _⟩
    · exact ⟨C, k, .ret .., e⟩
    · exact (Tree.ret_ne_node _ _ _ eq).elim
  | step st r ih =>
    rcases unfoldOverwrite p with rfl | ⟨v, b, c', d', names, fs, eq, rfl, tail⟩
    · exact ⟨C, tracks_exits e (.step st r)⟩
    rw [eq] at st
    obtain ⟨rfl, eq', out⟩ := write_inv st
    obtain ⟨F, _, _, s, t, e', _⟩ := expand_related e fs cur names out
    obtain ⟨G, m, r', em⟩ := ih (eq'.symm ▸ tail) (appends_step cur st).1.appends e'
    exact ⟨G, m, by simpa using Exits.step s (Exits.step t r'), em⟩

private theorem repeatFaults (r : (raW A V).Faults c h) (p : Overwrites τ x c d)
    (cur : Appends h.val τ x) (e : Tracks C h.val k.val) : (raW A V).Faults d k := by
  obtain ⟨f, m, a, κ, path, endAt, fault⟩ := r
  induction path generalizing d k C with
  | refl =>
    rcases unfoldOverwrite p with rfl | ⟨_, _, _, _, _, _, eq, _⟩
    · exact tracks_faults e ⟨_, _, a, κ, .refl .., endAt, fault⟩
    have id := Tree.node_act_inj (eq.symm.trans endAt)
    subst a
    obtain ⟨U, H, hu, hh, _⟩ := cur
    exact (sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨U, H, hu, hh⟩) fault).elim
  | step st path ih =>
    rcases unfoldOverwrite p with rfl | ⟨v, b, c', d', names, fs, eq, rfl, tail⟩
    · exact tracks_faults e ⟨_, _, a, κ, .step st path, endAt, fault⟩
    rw [eq] at st
    obtain ⟨_, eq', out⟩ := write_inv st
    obtain ⟨F, _, _, s, t, e', _⟩ := expand_related e fs cur names out
    have f := ih (eq'.symm ▸ tail) (appends_step cur st).1.appends e' endAt fault
    exact Halts.step s (Halts.step t f)

private theorem repeatDiv (r : (raW A V).Diverges c h) (p : Overwrites τ x c d)
    (cur : Appends h.val τ x) (e : Tracks C h.val k.val) : (raW A V).Diverges d k := by
  let I := fun (d : Tree (raSig A V).R X) (k : WStore A V) =>
    ∃ c h C, (raW A V).Diverges c h ∧ Overwrites τ x c d ∧ Appends h.val τ x ∧ Tracks C h.val k.val
  let J := fun d k => I d k ∨ (∃ f l, (raW A V).Step d k ∅ f l ∧ I f l) ∨ (raW A V).Diverges d k
  have done (d : Tree (raSig A V).R X) k (r : (raW A V).Diverges d k) :
      d = ⊥ ∨ ∃ B f l, (raW A V).Step d k B f l ∧ J f l := by
    rcases r.unfold with bot | ⟨B, f, l, st, dv⟩
    · exact .inl bot
    exact .inr ⟨B, f, l, st, .inr (.inr dv)⟩
  refine ⟨J, .inl ⟨c, h, C, r, p, cur, e⟩, ?_⟩
  rintro d k (⟨c, h, C, r, p, cur, e⟩ | ⟨f, l, st, il⟩ | dv)
  · rcases unfoldOverwrite p with rfl | ⟨v, b, c', d', names, fs, rfl, rfl, tail⟩
    · exact done _ _ (tracks_diverges e r)
    obtain ⟨_, _, _, s, r'⟩ := diverges_node r
    obtain ⟨_, eq, out⟩ := write_inv s
    obtain ⟨F, _, _, st, t, e', _⟩ := expand_related e fs cur names out
    exact .inr ⟨∅, _, _, st, .inr (.inl ⟨_, _, t, _, _, F, r', eq.symm ▸ tail,
      (appends_step cur s).1.appends, e'⟩)⟩
  · exact .inr ⟨∅, f, l, st, .inl il⟩
  · exact done d k dv

/-- Any finite or infinite sequence of overwrite eliminations, followed by
an arbitrary common subtree, preserves concrete RA observations up to logs. -/
theorem overwrites_replay (p : Overwrites τ x c d) (cur : Appends h.val τ x) :
    Replay c h d h := by
  have e := tracks_refl (fun _ => False) h.val
  exact ⟨fun f => repeatFaults f p cur e, fun r => repeatExits r p cur e,
    fun dv => repeatDiv dv p cur e⟩

end Silmaril.Proofs.SSA.RAMovingFrame
