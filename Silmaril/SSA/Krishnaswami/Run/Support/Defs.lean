module

public import Silmaril.SSA.Krishnaswami.Run.Equivariant.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Supports along a run (lab-assertions-theory.md 3.2 (a), (b))

In any machine:

* `StepN.supports`: after a step the tree is supported by a support of the tree before and the
  names the step shows.  `Step.fs`: so it has finite support.

For a machine whose actions invent no name, (I8):

* `StepN.names_subset`: the names a step shows are among a support of the tree, the names of
  the state before, and `B`.
* `Step.supports`: after a step that makes `B` private, the tree and the state are supported
  by a support of the tree before, the names of the state before, and `B`.
* `Exits.supp_subset`: the outcome of a run that exits has its support within a support of
  the tree and the names of the state.

A tree need not have finite support, so the statements are about a finite set that supports
the tree, not about `supp c`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

/-- (I8) An action invents no name: every outcome of a step has its support within that of
the action instance and the state. -/
def NoInvent : Prop :=
  ∀ (a : S.Act) (w : W) (O : Set (Res 𝔸 (S.Ret a.kind × W))), M.step a w = some O →
    ∀ o ∈ O, supp (𝔸 := 𝔸) o ⊆ supp a ∪ supp w

end Machine

end SSA
