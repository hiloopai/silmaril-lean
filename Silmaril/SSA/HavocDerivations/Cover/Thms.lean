module

public import Silmaril.SSA.HavocDerivations.Defs
import Silmaril.Proofs.SSA.HavocDerivations.Cover

/-! # Bounded heaps as an existential family of thread formulas -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "I" => model 𝔸

/-- A heap predicate represented by a standard thread formula determines
the split. This uses precision of the formula on token-free parts. -/
theorem formula_determinate {Q : Assn I Γ} {φ : FmlIn (thr 𝔸) Γ}
    (rep : φ.assn = liftA T Q) : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate :=
  Proofs.formula_determinate rep

/-- A single existential value suffices to describe every heap of size
at most n by a precise thread formula. Each witness lists keys only. -/
theorem bounded_cover (n : ℕ) :
    ∃ (A : sig.Ty) (φ : FmlIn (thr 𝔸) (A :: Γ)) (U : Assn I (A :: Γ)),
      φ.assn = liftA T U ∧ ∀ γ u, u ∈ U.ex.sat γ ↔ u.dom.card ≤ n :=
  Proofs.bounded_cover n

end SSA.HavocDerivations
