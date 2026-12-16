module

public import Silmaril.Proofs.SSA.AssertionCompleteness.Schema.Counters

/-! Implement primitive recursion in the region language. Carry the
unchanged input, remaining fuel, index and accumulator through a fix. -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.AssertionCompleteness.Schema.Proofs

open _root_.SSA Prog

abbrev State (X : S.Ty) : S.Ty := .prod (.prod X V) VV

variable {X : S.Ty}

def input : Prog (State X) X := fst.seq fst
def index : Prog (State X) V := snd.seq fst
def acc : Prog (State X) V := snd.seq snd

def tick (g : Prog (State X) V) : Prog (State X) (.sum V (State X)) :=
  ((fst.seq snd).seq (call .view)).branch ((fst.seq acc).seq inl)
    ((((fst.seq input).pair snd).pair (((fst.seq index).seq inc).pair (fst.seq g))).seq inr)

def primLoop (count base : Prog X V) (g : Prog (State X) V) : Prog X V :=
  ((ident.pair count).pair ((unit.seq zero).pair base)).seq (tick g).loop

private theorem tick_good (g : Prog (State X) V) (w : World) (x : D w X) (f : ℕ → ℕ)
    (hg : ∀ j k i y, Depth w j i → Depth w (f j) y →
      Good w (g.run w ((x, k), (i, y))) (Depth w (f (j + 1))))
    (r j : ℕ) (k i y : D w V) (hk : Depth w r k) (hi : Depth w j i) (hy : Depth w (f j) y) :
    Good w ((tick g).loop.run w ((x, k), (i, y))) (Depth w (f (j + r))) := by
  induction r generalizing j k i y with
  | zero =>
    change view w k = .inl .unit at hk
    change Good w (Tree.dagger ((tick g).run w) _) _
    rw [Tree.dagger_fix]
    simp only [tick, seq, fst, snd, acc, branch, run_view, inl, pureVal, Tree.ret_bind, hk,
      Sum.elim_inl, Nat.add_zero]
    exact Good.ret hy
  | succ r ih =>
    obtain ⟨a, ha, da⟩ := hk
    have he : (tick g).run w ((x, k), (i, y)) =
        Tree.bind (inc.run w i) fun i' => Tree.bind (g.run w ((x, k), (i, y))) fun y' =>
          Tree.ret (.inr ((x, a), (i', y'))) := by
      simp only [tick, seq, fst, snd, input, index, pair, branch, run_view, inr, pureVal,
        Tree.ret_bind, ha, Sum.elim_inr, Tree.bind_assoc]
    change Good w (Tree.dagger ((tick g).run w) _) _
    rw [Tree.dagger_fix, he, Tree.bind_assoc]
    apply (inc_good w j i hi).bind
    intro i' di
    rw [Tree.bind_assoc]
    apply (hg j k i y hi hy).bind
    intro y' dy
    rw [Tree.ret_bind, show j + (r + 1) = (j + 1) + r by omega]
    exact ih (j + 1) a i' y' da di dy

theorem primLoop_good (count base : Prog X V) (g : Prog (State X) V)
    (w : World) (x : D w X) (f : ℕ → ℕ) (n : ℕ)
    (hn : Good w (count.run w x) (Depth w n))
    (hb : Good w (base.run w x) (Depth w (f 0)))
    (hg : ∀ j k i y, Depth w j i → Depth w (f j) y →
      Good w (g.run w ((x, k), (i, y))) (Depth w (f (j + 1)))) :
    Good w ((primLoop count base g).run w x) (Depth w (f n)) := by
  simp only [primLoop, ident, pair, seq, unit, pureVal, Tree.bind_assoc, Tree.ret_bind]
  apply hn.bind
  intro k dk
  apply (zero_good w).bind
  intro i di
  apply hb.bind
  intro y dy
  simpa using tick_good g w x f hg n 0 k i y dk di dy

end Silmaril.SSA.AssertionCompleteness.Schema.Proofs
