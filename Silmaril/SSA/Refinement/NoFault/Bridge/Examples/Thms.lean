module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Examples.Defs
import Silmaril.Proofs.SSA.Refinement.NoFault.Bridge.Examples

/-! Independent examples of (O1)–(O3) of **Neel Krishnaswami**'s
*ssa-v2*, `notes/concurrent/refinement.md` §4.12, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NoFault.Examples

open Pool Nom SepAlg Machine.DetCounter Observations.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

/-- Eliminate a temporary lock in each branch of a real fork. The resulting
program is outside both released safety domains by `not_safe`. -/
theorem twoLocks_equiv :
    NoFault.EquivS (mach ℕ) sem (fun _ => ∅) ∅ twoLocks twoReturns owned :=
  BridgeProofs.twoLocks_equiv

/-- The fresh child returns at a named fitting start. The only-principal
result invariant fails even with an unrestricted post for the principal. -/
theorem child_gap :
    let u := ({0, 1}, Cfg.one Tbl.nil 0 twoReturns owned none, PUnit.unit)
    Free (mach ℕ) sem idle u ∧ ¬ FreeQ (mach ℕ) sem (only 0 (fun _ => Set.univ)) idle u :=
  BridgeProofs.child_gap

/-- The same outbox restriction excludes the fork with locks. -/
theorem twoLocks_not_returns :
    ¬ Outbox.Returns (mach ℕ) sem (fun _ => Set.univ) (fun _ => ∅) ∅ twoLocks owned :=
  fun h => not_returns (Outbox.constant twoLocks_equiv.2.shows.finRev h)

/-- Both programs fall outside the revised safety domain. -/
theorem twoLocks_not_safe :
    ¬ (mach ℕ).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) ∅ twoLocks owned :=
  fun h => twoLocks_not_returns (Outbox.valid_of_safe monotone_const monotone_const h).returns

end SSA.Refinement.NoFault.Examples
