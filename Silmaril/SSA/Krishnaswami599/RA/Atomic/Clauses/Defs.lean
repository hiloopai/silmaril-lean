module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Clauses.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

/-! ## `alloc_at` -/

/-- The clause of `alloc_at[x. Q](v)`.  The names of `Q` are known, and each `Q(u)` is precise.  The
part has a sub-part that is in `Q(v)` at the view of the new entry, for each new location `l` and
each timestamp `t`; the rest goes on with the whole cell `(1, Q, t)` at `l`, at the view
`V[l ↦ t]`. -/
def allocAtHolds599 (v : Val 𝔸) (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml)
    (K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸) : Prop :=
  ∃ Q : Fam, supp (𝔸 := 𝔸) Q ⊆ D ∧ (∀ u, RPrecise semR (app Q u)) ∧
    ∃ pQ p₀ : APart 𝔸 Fam Fml, Join pQ p₀ p ∧ ∀ l ∉ D, ∀ t, 0 < t → pQ ∈ semR (app Q v) (V.set l t) ∧
      ∀ p', Join p₀ (acell Fml l (ACell.full Q t)) p' → K (insert l D) (V.set l t) l p'

end Atomic

end RAV

end SSA
