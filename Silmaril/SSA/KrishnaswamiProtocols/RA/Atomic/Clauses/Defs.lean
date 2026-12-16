module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.Clauses.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Cell.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

/-! ## `alloc_at` -/

/-- The clause of `alloc_at(v)`.  For each new location `l` and each timestamp `t` there is a family
`Q`, with each `Q(u)` precise, such that the part has a sub-part in `Q(v)` at the view of the new
entry; the rest goes on with the whole cell `(1, Q, t)` at `l`, at the view `V[l ↦ t]`, and the
names of `Q` are known then.

The family is chosen after the location, and no name of it need be known before.  With the family
chosen first among those whose names are known, the clause cannot forget names
(notes/concurrent/ra/cas.md 3.4). -/
def Protocols.allocAtHolds (v : Val 𝔸) (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml)
    (K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸) : Prop :=
  ∀ l ∉ D, ∀ t, 0 < t → ∃ Q : Fam, (∀ u, RPrecise semR (app Q u)) ∧
    ∃ pQ p₀ : APart 𝔸 Fam Fml, Join pQ p₀ p ∧ pQ ∈ semR (app Q v) (V.set l t) ∧
      ∀ p', Join p₀ (acell Fml l (ACell.full Q t)) p' →
        K (insert l (D ∪ supp Q)) (V.set l t) l p'

end Atomic

end RAV

end SSA
