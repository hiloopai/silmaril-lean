module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Sharpness

/-!
# Termination matters for reversal

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§4.5(ii) and `lean/SSA/SC/Thread/DetCounterDiv.lean` at
`1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.
The nominal witness is his. The comparison on open pools is new.
-/

public section

namespace SSA.Refinement.DeterministicPools

open Nom SepAlg Machine Machine.DetCounter
open scoped ProdAlg

universe u

variable {A : Type u} [DecidableEq A] [Infinite A]

/-- Bottom keeps the token. The deterministic upper program releases
it and then diverges, enabling an additional observer endpoint.
Both trees are valid on runs. This separates a *fixed* bound. -/
theorem strict_divergent (s : Finset A) :
    let p : Part A Machine.DetCounter.Tok PUnit := (.held, emp)
    let sem := fun _ : PUnit => (Set.univ : Set (Part A Machine.DetCounter.Tok PUnit))
    let Sp := fun _ : Finset A => (∅ : Set (Part A Machine.DetCounter.Tok PUnit))
    let b := Tree.thrF (𝔸 := A) (Fml := PUnit) freeBot
    (mach A).psiDet PUnit s freeBot p.1 ∧ (mach A).Diverges freeBot p.1 ∧
      Pool.ValidRuns (X := PUnit) (mach A) sem (fun _ => Set.univ) Sp s ⊥ p ∧
      Pool.ValidRuns (mach A) sem (fun _ => Set.univ) Sp s b p ∧
      NoFault.LeS (mach A) sem Sp s ⊥ b p ∧ ¬ NoFault.LeS (mach A) sem Sp s b ⊥ p :=
  Proofs.strict_divergent s

end SSA.Refinement.DeterministicPools
