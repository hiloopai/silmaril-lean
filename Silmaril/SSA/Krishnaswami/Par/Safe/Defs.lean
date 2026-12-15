module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms
public import Silmaril.SSA.Krishnaswami.Run.Iter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Safe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Safety of a thread (lab-assertions-par.md 10.8)

A triple speaks of a run from a state `h · g`: the frame `g` is fixed at the start.  A thread of a
`par` runs in a frame that the other threads change.  `Safe I D c h Q` is the triple said one step
at a time, for a thread that shares a part of the state with others.

* `I`: the states that the shared part may be in.  With `I = {emp}` nothing is shared.
* `D`: names that the thread knows.  It supports the tree, and a step is asked for only if its
  private names avoid `D`; then `D` grows by the names that the step shows, as in `ExitsAv`.
* `Safe I D c h Q`: the greatest relation such that, from any state `h · s · g` with `s ∈ I`,
  the next action of `c` does not fault, and each of its steps goes to a state `h' · s' · g` with
  `s' ∈ I` from which the rest is safe with the part `h'`; and at `ret x`, `(x, h) ∈ Q D`.
* The postcondition `Q` may depend on the names known at the exit.  A region that returns a
  thread needs this (`Par/SafeSpawn.lean`): the thread is safe knowing those names.  Most
  postconditions do not depend on them, and are written `fun _ => Q`.

The rules:

* `safe_ret`, `Safe.bind`, `Safe.dagger` (loops), `Safe.mono`, `Safe.conseq`.
* `Safe.inter`: the rule of `par`.  Both threads share `I`.
* `Safe.triple`: a safe tree has the triple `P ∗ I ⟶ Q ∗ I`; `Safe.triple₀` for `I = {emp}`.
* `PersInv.toSafe`, `Triple.safe`: a tree with a triple whose actions may be moved to another
  frame (`Par/Acts.lean`) is safe, with nothing shared.
* `Sched.inter_triple`: the rule of `par` as a triple of the tree `c₁ ∥ c₂`.

No machine here is asked to satisfy (I8).  `Safe.triple` asks that it be equivariant.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- One unfolding of `Safe`. -/
def SafeF (I : Set W) (Q : Finset 𝔸 → Set (X × W)) (R : Finset 𝔸 → Tree S.R X → W → Prop)
    (D : Finset 𝔸) (c : Tree S.R X) (h : W) : Prop :=
  Supports (↑D : Set 𝔸) c ∧ (∀ x, c = Tree.ret x → (x, h) ∈ Q D) ∧
    ∀ s hs g w, s ∈ I → Join h s hs → Join hs g w →
      (∀ a κ, c = Tree.node a κ → M.step a w ≠ none) ∧
      ∀ B N c' w', M.StepN c w B N c' w' → Disjoint B D →
        ∃ h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w' ∧ R (D ∪ supp w ∪ N) c' h'

/-- `c` is safe with the part `h`, for the postcondition `Q`, sharing `I`, knowing the names
`D`.  The postcondition is given the names known at the exit. -/
def Safe (I : Set W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (Q : Finset 𝔸 → Set (X × W)) :
    Prop :=
  ∃ R : Finset 𝔸 → Tree S.R X → W → Prop, R D c h ∧ ∀ D c h, R D c h → M.SafeF I Q R D c h

end Machine

end SSA
