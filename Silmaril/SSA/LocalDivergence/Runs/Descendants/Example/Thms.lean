module

public import Silmaril.SSA.LocalDivergence.Runs.Descendants.Thms
public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Descendants.Example

/-!
# A single-round certificate for a permanently detached sender

Independent example for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget.Child

open Nom SepAlg Pool UniformSwap.Contact.Descendants
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

variable {Z : Type} [Nominal ℕ Z] (J : Set (Input ℕ × Owned)) (sc : Finset ℕ) (τ : Input ℕ → Z)

/-- The parent may switch from a mode to remembering an ID once.
The certificate works for every invariant and every projection. -/
theorem contactRank : Rank (model ℕ).Mt (thr ℕ).sem sc source τ J
    (fun z => z.1.elim (fun _ => 1) (fun _ => 0) : _ → ℕ) (fun z => supp z.1) :=
  Proofs.rank J sc τ

end SSA.Designated.SC.Std.LockBudget.Child
