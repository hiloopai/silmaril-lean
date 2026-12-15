module

public import Silmaril.SSA.Krishnaswami.Run.Basic.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Equivariant.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs are carried by permutations (lab-assertions-theory.md 3.2 (c), first half)

For a machine whose steps are equivariant, a permutation takes a step of a run to a step,
and so a run to a run that ends in the same way.

* `Machine.Equivariant`: `⟦π · a⟧ (π · w) = π · ⟦a⟧ w`.
* `Step.smul`, `Exits.smul`, `Reaches.smul`, `Faults.smul`, `Blocked.smul`, `Diverges.smul`.

* `out_smul`: `out(π · c, π · w) = π · out(c, w)`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

/-- The steps are equivariant: `⟦π · a⟧ (π · w) = π · ⟦a⟧ w`. -/
def Equivariant : Prop :=
  ∀ (π : FinPerm 𝔸) (a : S.Act) (w : W),
    M.step (π • a) (π • w) = (M.step a w).map fun O => (π • ·) '' O

end Machine

end SSA
