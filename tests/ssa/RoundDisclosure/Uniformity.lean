module

import Silmaril.SSA.RoundDisclosure.Thms
import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Defs
import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms

/-! Check the quantifiers directly against Neel Krishnaswami's run rule.
This equivalence does not assert either side. -/

open SSA SSA.Nom SSA.Pool SSA.Pool.RoundDisclosure
open scoped Pointwise ProdAlg

private noncomputable abbrev standard (A : Type) [DecidableEq A] [Infinite A] :=
  SC.EqSemRuns.pool (Designated.SC.Std.thr A) Std.equivariantD16 Std.noInventD16 Heap.w1 Std.localActD16

private theorem same_premises (A : Type) [DecidableEq A] [Infinite A] :
    (standard A).Unif ↔
      ∀ {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]
        {Q : Set (Y × Resource A)} {J : Set (X × Resource A)} {K : Set (Z × Resource A)}
        {sc : Finset A} {c : X → Code A (Y ⊕ X)} {b : Z → Code A (Y ⊕ Z)} {τ : X → Z},
        Square sc Q J K c b τ → ∀ {D : Finset A} {x : X} {p : Resource A},
          sc ⊆ D → Supports (↑D : Set A) (Tree.ret x : Code A X) → (x, p) ∈ Machine.namesPost J D →
          (standard A).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger b (τ x)) p := by
  constructor
  · intro h X Y Z _ _ _ Q J K sc c b τ s D x p sub hx hp
    exact h s.exit s.inv s.inv' s.body s.body' s.project s.forward trivial s.valid s.valid' s.round sub hx hp
  · intro h X Y Z _ _ _ Q J K sc c b τ q j k a a' f map _ v v' ord D x p sub hx hp
    exact h ⟨q, j, k, a, a', f, map, v, v', ord⟩ sub hx hp

example : ¬ BeforeResult Nat := not_beforeResult
