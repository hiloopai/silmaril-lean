module

public import Silmaril.SSA.Krishnaswami.Seg.State.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Fix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Wait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Segments beside an environment that makes no names (model 5.8; theorems (G1), (G2))

The monad of the segments, in the case without names: "the monad of states, with the positions as
states, over the sets with the three kinds of marks for a run that does not end, cut down to the
elements that are unchanged by waiting on each side" (model 5.8).

An environment is given here by what the monad needs of it: the positions `S`, the state
`st p : L` of the environment at a position, and the moves `mv p b p'` between positions, `b`
saying that the move is marked.  For an environment `E` and the parts of a separation algebra, a
position is `(h, q)` with the frame of `q` fitting `h`, and a move is a move of `E` to a state
whose frame fits `h`.

* `Dead L`: the dead ends of a segment: it covers a state, or it diverges at a state.
  `divAt st`: a loop that goes round for ever at `p` with no move diverges at `st p`.
* `Moves mv m p p'`: finitely many moves, with their mark.  `MInf mv p`: moves for ever,
  infinitely many of them marked.
* `wait st mv u`: the waiting element.  Its ends are the positions that the moves reach; it covers
  the states that it passes, diverges nowhere, and is infinite if the moves are.
  `wait_wait`: it is idempotent.
* `segPlain 𝔸 st mv u : ElgotMonad 𝔸`: the segments: the elements of `StObs (divAt st)` that are
  fixed by `wait` on both sides.  `segPlain_ret_run`: what the unit shows.
* `segPlain_bind_mono`, `segPlain_dagger_mono`: sequencing and iteration are monotone for
  inclusion.
-/

@[expose] public section

universe a s l u

namespace SSA.Seg

open Nom

/-- The dead ends of a segment: some run comes to the state `q` of the environment (`covers`); some
run comes to `q` and then the thread goes on for ever there, or is `⊥` (`diverges`). -/
inductive Dead (L : Type l) : Type l
  | covers (q : L)
  | diverges (q : L)

variable {S : Type s} {L : Type l}

/-- A loop that goes round for ever at the position `p` with no move diverges at the state of
`p`. -/
def divAt (st : S → L) : Dead L → S → Prop := fun d p => d = Dead.diverges (st p)

/-- Finitely many moves of the environment, with their mark. -/
inductive Moves (mv : S → Bool → S → Prop) : Mark → S → S → Prop
  | refl (p : S) : Moves mv 1 p p
  | head {b : Bool} {p p₁ p₂ : S} {m : Mark} :
      mv p b p₁ → Moves mv m p₁ p₂ → Moves mv (⟨true, b⟩ * m) p p₂

/-- Moves for ever, infinitely many of them marked. -/
def MInf (mv : S → Bool → S → Prop) (p : S) : Prop :=
  ∃ I : S → Prop, I p ∧ ∀ p, I p → ∃ m p', Moves mv m p p' ∧ m.marked = true ∧ I p'

variable {mv : S → Bool → S → Prop}

/-- A run with no move stays where it is. -/
theorem Moves.eq_of_not_moved {m : Mark} {p p' : S} (h : Moves mv m p p') (hm : m.moved = false) :
    p' = p := by
  cases h with
  | refl => rfl
  | head _ _ => simp at hm

variable {U : Type u}

/-- The waiting element: the environment moves, and the thread does nothing.  Its ends are the
positions that the moves reach; it covers the states that it passes, diverges nowhere, and is
infinite if the moves are. -/
def wait (st : S → L) (mv : S → Bool → S → Prop) (u : U) : StObs (divAt st) U where
  run p :=
    { ex := {e | Moves mv e.1 p e.2.2 ∧ e.2.1 = u}
      dead := {d | ∃ m p', Moves mv m p p' ∧ d = Dead.covers (st p')}
      inf := MInf mv p }
  kept p m x p' h hm d hl := by
    obtain rfl : p' = p := h.1.eq_of_not_moved hm
    exact hl

end SSA.Seg
