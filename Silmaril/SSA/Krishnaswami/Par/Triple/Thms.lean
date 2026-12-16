module

public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms
public import Silmaril.SSA.Krishnaswami.Par.Agree.Thms
public import Silmaril.SSA.Krishnaswami.Run.Triple.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.Triple

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Triple.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The triple of a pool (lab-assertions-par.md 7.2)

* `PExits.proj`: projection.  Let both threads of a pool have `PersInv`, on separate parts.
  In a run of the pool that exits, the steps of each thread are a run of that thread from
  its own part alone, and the last state is the two last parts and the frame.
* `par_triple`: so the pool has the triple of the rule `par`: if `c₁ : P₁ ⟶ Q₁` and `c₂ : P₂ ⟶ Q₂`
  then from `h₁ · h₂ · u` every exit of the pool is `h₁' · h₂' · u` with `(x, h₁') ∈ Q₁` and `(y, h₂') ∈ Q₂`.
  Both threads may inhale.
* `par_triple_ghost`: the same in the machine with ghost steps, for trees whose actions
  are those of typed terms.  No invariant is assumed: it comes from the triples.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem PExits.disjoint {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') : Disjoint B D :=
  PExits.proof_disjoint h

/-- A step in a frame is a step from the part alone. -/
theorem PersInv.step_alone {J : Tree S.R X → W → Prop} (hJ : M.PersInv J) {c c' : Tree S.R X}
    {h g w w' h' : W} {B : Finset 𝔸} (hc : J c h) (hj : Join h g w) (hs : M.Step c w B c' w')
    (hj' : Join h' g w') : M.Step c h B c' h' :=
  PersInv.proof_step_alone hJ hc hj hs hj'

/-- Projection: the steps of each thread of a pool are a run from its own part. -/
theorem PExits.proj {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {w w' : W} {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    ∀ {h₁ h₂ u r₁ : W}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      ∃ B₁ B₂ h₁' h₂' r₁', M.Exits c₁ h₁ B₁ x h₁' ∧ M.Exits c₂ h₂ B₂ y h₂' ∧
        Join h₂' u r₁' ∧ Join h₁' r₁' w' ∧ B₁ ⊆ B ∧ B₂ ⊆ B :=
  @PExits.proof_proj 𝔸 _ _ S W _ _ _ M X Y _ _ J L hJ hL D c₁ c₂ w w' B x y h

/-- The triple of a pool of two threads, each with its triple.  Both may inhale. -/
theorem par_triple {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (hT₁ : M.Triple c₁ P₁ Q₁)
    (hT₂ : M.Triple c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁)
    (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {h₁ h₂ u r₁ w : W} (hh₁ : h₁ ∈ P₁) (hh₂ : h₂ ∈ P₂)
    (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) {D : Finset 𝔸}
    (hD : sQ₁ ∪ sQ₂ ⊆ D) {B : Finset 𝔸} {x : X} {y : Y} {w' : W}
    (h : M.PExits D c₁ c₂ w B x y w') :
    ∃ h₁' h₂' r₁', Join h₂' u r₁' ∧ Join h₁' r₁' w' ∧ (x, h₁') ∈ Q₁ ∧ (y, h₂') ∈ Q₂ :=
  proof_par_triple hJ hL hT₁ hT₂ hQ₁ hQ₂ hh₁ hh₂ hc₁ hc₂ hu hw hD h

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The triple of a pool, in the machine with ghost steps.  The base actions satisfy (I9);
the trees have the actions of typed terms, and may inhale. -/
theorem par_triple_ghost (hW1 : NomSepAlg.W1 𝔸 W)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (GAct El M₀) c₁) (hA₂ : Acts (GAct El M₀) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂)
    {h₁ h₂ u r₁ w : W} (hh₁ : h₁ ∈ P₁) (hh₂ : h₂ ∈ P₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    {D : Finset 𝔸} (hD : sQ₁ ∪ sQ₂ ⊆ D) :
    (∀ e₁ e₂ w', (M₀.withGhost El).PReaches D c₁ c₂ w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → (M₀.withGhost El).step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → (M₀.withGhost El).step a w' ≠ none)) ∧
    ∀ B x y w', (M₀.withGhost El).PExits D c₁ c₂ w B x y w' →
      ∃ h₁' h₂' r₁', Join h₂' u r₁' ∧ Join h₁' r₁' w' ∧ (x, h₁') ∈ Q₁ ∧ (y, h₂') ∈ Q₂ :=
  proof_par_triple_ghost hW1 hA₁ hA₂ hT₁ hT₂ hQ₁ hQ₂ hh₁ hh₂ hu hw hD

end Ghost

end Machine

end SSA
