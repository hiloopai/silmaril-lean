module

public import Silmaril.SSA.Krishnaswami.Par.Local.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Acts.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The invariants, from a condition on each action (theory 0.5 (I9); lab-assertions-par.md 6.4)

* `LocalAct a`: the action `a` does not consult the frame.  From a part `h` on which it does
  not fault, it does not fault in `h · g`, each outcome there is `h' · g`, and it is an outcome
  in every other frame that its names avoid.  This is (I9), stated for representatives and
  for every part on which the action does not fault.
* `PersAct a`: the same, but an outcome `h' · g` is asked to be an outcome in the frame `g₂` only
  when `h' · g₂` is defined.  An `inhale` has this (`Par/Ghost.lean`).
* `Acts 𝒜 c`: every action of the tree `c` is in `𝒜`.
* `persInv_acts`, `localInv_acts`: if every action in `𝒜` has `PersAct` (`LocalAct`), then
  "the actions of `c` are in `𝒜`, and `c` does not fault from `h` alone" is a `PersInv` (`LocalInv`).

So a tree with a triple has the invariant from each state of its precondition: a triple
gives "does not fault from `h` alone", with the frame `emp`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- An action that may inhale. -/
structure PersAct (a : S.Act) : Prop where
  safe : ∀ {h g w : W}, M.step a h ≠ none → Join h g w → M.step a w ≠ none
  frame : ∀ {h g w : W} {O : Set (Res 𝔸 (S.Ret a.kind × W))} {B : Finset 𝔸} {b : S.Ret a.kind}
    {w' : W}, M.step a h ≠ none → Join h g w → M.step a w = some O → Res.mk B (b, w') ∈ O →
    B ⊆ supp (b, w') → Disjoint B (supp a) → Disjoint B (supp w) → ∃ h', Join h' g w'
  move : ∀ {h g w : W} {O : Set (Res 𝔸 (S.Ret a.kind × W))} {B : Finset 𝔸} {b : S.Ret a.kind}
    {w' h' g₂ w₂ w₂' : W}, M.step a h ≠ none → Join h g w → M.step a w = some O →
    Res.mk B (b, w') ∈ O → B ⊆ supp (b, w') → Disjoint B (supp a) → Disjoint B (supp w) →
    Join h' g w' → Join h g₂ w₂ → Join h' g₂ w₂' → Disjoint B (supp g₂) →
    ∃ O₂, M.step a w₂ = some O₂ ∧ Res.mk B (b, w₂') ∈ O₂

/-- An action that does not consult the frame: (I9). -/
structure LocalAct (a : S.Act) : Prop where
  safe : ∀ {h g w : W}, M.step a h ≠ none → Join h g w → M.step a w ≠ none
  frame : ∀ {h g w : W} {O : Set (Res 𝔸 (S.Ret a.kind × W))} {B : Finset 𝔸} {b : S.Ret a.kind}
    {w' : W}, M.step a h ≠ none → Join h g w → M.step a w = some O → Res.mk B (b, w') ∈ O →
    B ⊆ supp (b, w') → Disjoint B (supp a) → Disjoint B (supp w) → ∃ h', Join h' g w'
  move : ∀ {h g w : W} {O : Set (Res 𝔸 (S.Ret a.kind × W))} {B : Finset 𝔸} {b : S.Ret a.kind}
    {w' h' g₂ w₂ : W}, M.step a h ≠ none → Join h g w → M.step a w = some O →
    Res.mk B (b, w') ∈ O → B ⊆ supp (b, w') → Disjoint B (supp a) → Disjoint B (supp w) →
    Join h' g w' → Join h g₂ w₂ → Disjoint B (supp g₂) →
    ∃ w₂' O₂, Join h' g₂ w₂' ∧ M.step a w₂ = some O₂ ∧ Res.mk B (b, w₂') ∈ O₂

/-- Every action of the tree is in `𝒜`. -/
def Acts (𝒜 : S.Act → Prop) (c : Tree S.R X) : Prop :=
  ∃ I : Tree S.R X → Prop, I c ∧
    ∀ (c : Tree S.R X) (a : S.Act) (κ : S.R a → Tree S.R X), I c → c = Tree.node a κ →
      𝒜 a ∧ ∀ r, I (κ r)

end Machine

end SSA
