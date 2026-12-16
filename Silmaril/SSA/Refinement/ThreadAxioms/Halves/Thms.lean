module

public import Silmaril.SSA.Refinement.ThreadAxioms.Halves.Defs
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Halves

/-!
# The unguarded SC exchange axiom fails even on two valid regions

Independent consequence of Neel Krishnaswami's G4 in *ssa-v2*,
`notes/concurrent/refinement.md` §§4.3, 4.12. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted.Ref.ThreadAxioms.Halves

open Nom Pool
open scoped Pointwise ProdAlg
open SC.Std (model thr)

/-- This is an instance of the original law for any auxiliary axiom
family and typing predicate. -/
theorem law (𝓔 : CEffAlg (thr ℕ)) (Ax : CAx (thr ℕ)) (Ty : CJudg (thr ℕ) 𝓔 → Prop) :
    CLaw 𝓔 Ax Ty true post left right pre := by
  unfold left right
  exact CLaw.acquireAcquire _ _ _

/-- Universal partial validity and the original four observations. -/
theorem valid : SC.CValidReg post left pre ∧ SC.CValidReg post right pre ∧ SC.PoolEqAt left right pre :=
  Proofs.valid

/-- At the same supported valuation and part, both directions fail
the fifth observation. -/
theorem incomparable :
    ∃ γ, ∃ q ∈ pre.sat γ, ∃ D : Finset ℕ, supp γ ⊆ D ∧ supp q.1 ⊆ D ∧
      ¬ ShowsStuckS (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) D (left.den γ) (right.den γ) q.1 ∧
      ¬ ShowsStuckS (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) D (right.den γ) (left.den γ) q.1 :=
  Proofs.incomparable

/-- Thus the syntax comparison fails even on the common validity domain. -/
theorem fails : ¬ OnDomain left right pre :=
  fun cmp => let ⟨γ, q, hq, D, hD, hp, bad, _⟩ := incomparable
    bad ((typed cmp valid.1 valid.2.1).2 γ q hq D hD hp).1

end SSA.Interpreted.Ref.ThreadAxioms.Halves
