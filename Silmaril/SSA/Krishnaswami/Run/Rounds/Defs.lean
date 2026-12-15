module

public import Silmaril.SSA.Krishnaswami.Run.Iter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Rounds.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The runs of a loop, round by round (lab-assertions-theory.md 3.8 (b), (c))

A run of `c† x` does not show its rounds, because a round that performs no action leaves no
step.  This file describes the runs of `c† x` by the runs of the rounds.

For a tree `e : T (Y + X)`, read as what remains of the current round, and with `e ; [ret, c†]`
written `res e`:

* `RExits c D e w B y w'`: a run of `e`, then runs of `c x₁`, `c x₂`, …, the last of which exits
  with `inl y`.  `Exits.rounds` and `RExits.exits` say that these are the runs of `res e` that
  exit, up to the choice of names.
* `RHalts P c D e w`: likewise for a run that reaches a node with `P`; `Halts.rounds`,
  `RHalts.halts`.
* `LoopDiverges c D x w`: `(x, w)` is in the greatest set `𝓓` of 3.8 (c).  `Diverges.rounds`,
  `LoopDiverges.diverges`.

The unfoldings `c⁽ⁿ⁾` of 3.8 (b) are not defined; the inductive predicates take their place.
In each predicate the names a round generates avoid `D`.

`FunSupports.dagger`: `†` preserves supports.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A run of `e`, then of rounds of `c`, that exits the loop with `y`. -/
inductive RExits (c : X → Tree S.R (Y ⊕ X)) (D : Finset 𝔸) :
    Tree S.R (Y ⊕ X) → W → Finset 𝔸 → Y → W → Prop
  | done {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} :
      M.Exits e w B (Sum.inl y) w' → Disjoint B D → RExits c D e w B y w'
  | next {e : Tree S.R (Y ⊕ X)} {w w₁ w' : W} {B B' : Finset 𝔸} {x' : X} {y : Y} :
      M.Exits e w B (Sum.inr x') w₁ → Disjoint B D → RExits c D (c x') w₁ B' y w' →
      RExits c D e w (B ∪ B') y w'

/-- As `RExits`, and the names of a round also avoid those of the rounds before it. -/
inductive RExitsG (c : X → Tree S.R (Y ⊕ X)) :
    Finset 𝔸 → Tree S.R (Y ⊕ X) → W → Finset 𝔸 → Y → W → Prop
  | done {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} :
      M.Exits e w B (Sum.inl y) w' → Disjoint B D → RExitsG c D e w B y w'
  | next {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w₁ w' : W} {B B' : Finset 𝔸} {x' : X} {y : Y} :
      M.Exits e w B (Sum.inr x') w₁ → Disjoint B D → RExitsG c (D ∪ B) (c x') w₁ B' y w' →
      RExitsG c D e w (B ∪ B') y w'

/-- A run of `e`, then of rounds of `c`, that reaches a node with `P`. -/
inductive RHalts (P : S.Act → W → Prop) (c : X → Tree S.R (Y ⊕ X)) (D : Finset 𝔸) :
    Tree S.R (Y ⊕ X) → W → Prop
  | here {e : Tree S.R (Y ⊕ X)} {w : W} : M.Halts P e w → RHalts P c D e w
  | next {e : Tree S.R (Y ⊕ X)} {w w₁ : W} {B : Finset 𝔸} {x' : X} :
      M.Exits e w B (Sum.inr x') w₁ → Disjoint B D → RHalts P c D (c x') w₁ → RHalts P c D e w

/-- The greatest set `𝓓` of 3.8 (c). -/
def LoopDiverges (c : X → Tree S.R (Y ⊕ X)) (D : Finset 𝔸) (x : X) (w : W) : Prop :=
  ∃ 𝓓 : X → W → Prop, 𝓓 x w ∧ ∀ x w, 𝓓 x w → M.Diverges (c x) w ∨
    ∃ B x' w', M.Exits (c x) w B (Sum.inr x') w' ∧ Disjoint B D ∧ 𝓓 x' w'

/-- `e` diverges, or exits to a state of the loop in `𝓓`. -/
def RDiverges (c : X → Tree S.R (Y ⊕ X)) (D : Finset 𝔸) (e : Tree S.R (Y ⊕ X)) (w : W) : Prop :=
  M.Diverges e w ∨
    ∃ B x' w', M.Exits e w B (Sum.inr x') w' ∧ Disjoint B D ∧ M.LoopDiverges c D x' w'

end Machine

end SSA
