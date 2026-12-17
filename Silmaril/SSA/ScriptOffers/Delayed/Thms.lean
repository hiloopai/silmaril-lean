module

public import Silmaril.SSA.ScriptOffers.Batch.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Round.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Restriction.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Delayed

/-! Extracting scripts whose feedback is strictly after a mark. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
variable {v : Site E X}

/-- A sound target entry and marked source loop admit delayed open
source runs at *all* sufficiently large depths. New names can be
confined to any given infinite set. -/
theorem extract_delayed (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (e : Entry sc J d τ v) (sound : Sound (model A).Mt (thr A).sem E (v.names, v.pool, v.state))
    (inf : (sys (model A).Mt (thr A).sem E).Inf (shadow c v)) :
    ∃ n, ∀ m ≥ n, ∀ U : Set A, U.Infinite →
      ∃ r : Batch v c m, r.delayed ∧ ∀ i, (↑(r.xs i).1 : Set A) ⊆ ↑v.names ∪ U :=
  Proofs.extract_delayed sq e sound inf

end SSA.Designated.SC.Std.ScriptOffers
