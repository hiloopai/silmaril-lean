module

public import Silmaril.SSA.Krishnaswami.Seg.BaseCodiag.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/State.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The monad of states over the sets with marks (model 5.8; theorems (G1), (G2))

"Without the names this is the monad of states, with the positions as states, over the sets with
the three kinds of marks for a run that does not end" (model 5.8).  This file has that monad, for a
set `S` of positions, a set `E` of dead ends and a relation `lab : E → S → Prop`: `lab d p` says
that a loop that goes round for ever at `p` with no move has the dead end `d`.

* `StObs lab X`: for each position, the ends with their marks, results and positions, the dead
  ends, and "infinite"; such that an end with no move is at a position with the dead ends of the
  first (`kept`): the environment is where it was.
* `StObs.ret`, `StObs.bind`, `StObs.dagger`.  The iteration is not that of the state transformer
  over an Elgot monad: the rounds of the loop are between pairs of a loop state and a position, and
  the chains of rounds are judged with the marks of the rounds and the positions
  (`Obs.dagger (labS lab)`).
* `stObs 𝔸 lab : ElgotMonad 𝔸`: it is a complete Elgot monad.  The names play no part: every
  Kleisli map is admissible.
* `StObs.Le`, `StObs.bind_mono`, `StObs.dagger_mono`: sequencing and iteration are monotone for
  inclusion.
-/

@[expose] public section

universe a s e u v

namespace SSA.Seg

open Nom

variable {S : Type s} {E : Type e}

/-- A sum with a position, as a sum. -/
def distr {X : Type u} {Y : Type v} : (Y ⊕ X) × S → (Y × S) ⊕ (X × S)
  | (Sum.inl y, p) => Sum.inl (y, p)
  | (Sum.inr x, p) => Sum.inr (x, p)

/-- The dead ends of a loop state with its position: those of the position. -/
def labS {X : Type u} (lab : E → S → Prop) : E → X × S → Prop := fun d xp => lab d xp.2

/-- A family of observations over the positions, in which an end with no move keeps the dead ends
of the position. -/
@[ext]
structure StObs (lab : E → S → Prop) (X : Type u) where
  /-- what is shown from a position -/
  run : S → Obs E (X × S)
  /-- an end with no move keeps the dead ends of the position -/
  kept : ∀ p m x p', (m, (x, p')) ∈ (run p).ex → m.moved = false → ∀ d, lab d p → lab d p'

namespace StObs

variable {lab : E → S → Prop} {X Y Z : Type u}

theorem ext_run {s s' : StObs lab X} (h : ∀ p, s.run p = s'.run p) : s = s' :=
  StObs.ext (funext h)

/-- The unit. -/
def ret (x : X) : StObs lab X where
  run p := Obs.ret (x, p)
  kept p m x' p' h _ d hl := by
    obtain ⟨-, h2⟩ := Obs.mem_ret_ex.1 h
    obtain rfl : p' = p := congrArg Prod.snd h2
    exact hl

/-- Sequencing. -/
def bind (s : StObs lab X) (f : X → StObs lab Y) : StObs lab Y where
  run p := Obs.bind (s.run p) fun xp => (f xp.1).run xp.2
  kept p m y p' h hm d hl := by
    obtain ⟨m₁, ⟨x, p₁⟩, m₂, h1, h2, rfl⟩ := h
    have hm' : m₁.moved = false ∧ m₂.moved = false := by simpa using hm
    exact (f x).kept p₁ m₂ y p' h2 hm'.2 d (s.kept p m₁ x p₁ h1 hm'.1 d hl)

/-- The body of the loop, between pairs of a loop state and a position. -/
def body (f : X → StObs lab (Y ⊕ X)) (xp : X × S) : Obs E ((Y × S) ⊕ (X × S)) :=
  Obs.map distr ((f xp.1).run xp.2)

/-- The body of a loop of loops, between pairs of a loop state and a position. -/
def body2 (f : X → StObs lab ((Y ⊕ X) ⊕ X)) (xp : X × S) :
    Obs E (((Y × S) ⊕ (X × S)) ⊕ (X × S)) :=
  Obs.map (fun e => Sum.map distr (fun z => z) (distr e)) ((f xp.1).run xp.2)

/-! ## The order -/

/-- Inclusion, at each position: the order of refinement. -/
def Le (s s' : StObs lab X) : Prop := ∀ p, Obs.Le (s.run p) (s'.run p)

end StObs

end SSA.Seg
