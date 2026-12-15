module

public import Silmaril.SSA.Krishnaswami.Seg.NamesMonad.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Fix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesWait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Segments beside an environment with names (model 5.8, "Segments with names"; (G1), (G2))

* `NEnv 𝔸 P L`: what the segments need of an environment with names: its names `G`, the moves
  between positions with the names they make and their mark, the two dead ends of a position, and
  that the permutations that fix `G` commute with the moves, that the names made are fresh, and
  that a move invents no name.  It does not depend on `SSA/Par/Along*.lean`.  For an environment
  `E` with `E.Named G` there, a position is `(h, q)`: a part, and a state of `E` with a finite
  support; a move is a move of `E` to a state whose frame fits `h`, making names apart from `G`,
  `h` and `q`.  The set `D` of the names known is not to be in the position.  With `D` in it the
  end of `new a; ret x` would be the class `ν{a}. (x, (D ∪ {a}, h, q))`, which is not the end
  `(x, (D, h, q))` of `ret x`; and the two trees agree along frames.  The monad laws use of
  `fresh` only that the names made are apart from `G`.
* `NMoves E m p N p'`: finitely many moves, with their mark and the names made.  `NMInf E p`:
  moves for ever, infinitely many of them marked.
* `waitS E`: the waiting element: its ends are the classes `νN. p'` of the positions that the
  moves reach, under the names made; it covers the states that it passes, diverges nowhere, and
  is infinite if the moves are.  `waitS_waitS`: it is idempotent.
* `segN 𝔸 E : ElgotMonad 𝔸`: the segments beside `E`: the families of `nseg` that are unchanged
  by waiting on each side.  `segN_ret_run`: what the unit shows.
-/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

/-- An environment with names, as the segments need it.  `P` are the positions and `L` the dead
ends. -/
structure NEnv (𝔸 : Type a) [DecidableEq 𝔸] [Infinite 𝔸] (P : Type p) [Nominal 𝔸 P]
    (L : Type l) [Nominal 𝔸 L] where
  /-- the names of the environment -/
  G : Finset 𝔸
  /-- a move between positions, with the names it makes; `true` if it is marked -/
  move : P → Finset 𝔸 → Bool → P → Prop
  /-- the dead end "covers the state of the environment at the position" -/
  cov : P → L
  /-- the dead end "diverges at the state of the environment at the position" -/
  div : DeadAt 𝔸 P L
  /-- a permutation that fixes `G` commutes with the moves -/
  move_eqv : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ p N b p', move p N b p' →
    move (π • p) (N.map π.toEmbedding) b (π • p')
  /-- `cov` commutes with the permutations -/
  cov_eqv : ∀ (π : FinPerm 𝔸) (p : P), cov (π • p) = π • cov p
  /-- the names made are apart from `G` and fresh for the position -/
  fresh : ∀ p N b p', move p N b p' → Disjoint N (G ∪ supp p)
  /-- a move invents no name: the names of the position after it are in `G`, the position
  before, and the names made -/
  made : ∀ p N b p', move p N b p' → supp p' ⊆ G ∪ (supp p ∪ N)

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

/-- Finitely many moves of the environment, with their mark and the names made. -/
inductive NMoves (E : NEnv 𝔸 P L) : Mark → P → Finset 𝔸 → P → Prop
  | refl (p : P) : NMoves E 1 p ∅ p
  | head {b : Bool} {p p₁ p₂ : P} {N N' : Finset 𝔸} {m : Mark} :
      E.move p N b p₁ → NMoves E m p₁ N' p₂ → NMoves E (⟨true, b⟩ * m) p (N ∪ N') p₂

/-- Moves for ever, infinitely many of them marked. -/
def NMInf (E : NEnv 𝔸 P L) (p : P) : Prop :=
  ∃ I : P → Prop, I p ∧ ∀ p, I p → ∃ m N p', NMoves E m p N p' ∧ m.marked = true ∧ I p'

variable {E : NEnv 𝔸 P L}

/-! ## The waiting element -/

variable (E)

/-- What waiting shows from a position: the environment moves, and the thread does nothing. -/
def waitN (p : P) : NObs 𝔸 P L Pt.{u} where
  ex := {e | ∃ N p', NMoves E e.1 p N p' ∧ e.2 = Res.mk N (Pt.pt, p')}
  dead := {d | ∃ m N p', NMoves E m p N p' ∧ d = Res.mk N (E.cov p')}
  inf := NMInf E p

end SSA.Seg
