module

public import Silmaril.SSA.SameToken.Zero.Defs
public import Silmaril.SSA.SameToken.Read.Thms
public import Silmaril.SSA.UniformTotal.Levels.Defs
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Defs
import Silmaril.Proofs.SSA.SameToken.Example

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

variable {ℓ a i j : ℕ} {D : Finset ℕ} {o : Obs} {O : Finset ℕ}

/-- Even points-to-any formulas determine the lock map, though they
need not determine the heap. -/
theorem fixedLocks (A : Type) [DecidableEq A] [Infinite A] : FixedLocks (thr A).sem :=
  Proofs.fixedLocks A

/-- The lock is unheld and admits a fitting start above any
reservation, for any return type of the standard calculus. -/
theorem entry (l : SSA.Std.sigD16.LTy) (ℓ a : ℕ) (o : Obs) (v : Val ℕ) (D : Finset ℕ) :
    NoHeld (input ℓ a o v).1 ∧ heldLevels T.lvl (input ℓ a o v).1 = ∅ ∧
      HasStart (model ℕ).sig ((model ℕ).lab l) T.sem D (input ℓ a o v).1 :=
  Proofs.entry l ℓ a o v D

/-- A reservation supporting the holding covers both addresses. -/
theorem names (cover : supp (input ℓ a o (.num i)).1 ⊆ D) : ℓ ∈ D ∧ a ∈ D :=
  Proofs.names cover

/-- Bare return uniformly bounds the probe on one input, for any token. -/
theorem singleton (ℓ a i : ℕ) (o : Obs) (s : Finset ℕ) :
    Uniform (post ℓ a o) s (probe ℓ a) {input ℓ a o (.num i)} :=
  Proofs.singleton ℓ a i o s

/-- There is no common upper tree even when the reservation is fixed first. -/
theorem no_common (different : i ≠ j) (hl : ℓ ∈ D) (ha : a ∈ D) (allowed : o.Allows 0 O)
    (b : T.Tr ((model ℕ).lab K)) :
    ¬ (Bounds (post ℓ a o) D (probe ℓ a) b (input ℓ a o (.num i)) ∧
       Bounds (post ℓ a o) D (probe ℓ a) b (input ℓ a o (.num j))) :=
  Proofs.no_common different hl ha allowed b

/-- Amalgamation fails with identical tokens, including the explicit
ceiling-zero token with exact empty lockset and the absent token. -/
theorem counterexample (different : i ≠ j) (allowed : o.Allows 0 O) (ℓ a : ℕ) (s : Finset ℕ) :
    let P := {input ℓ a o (.num i)} ∪ {input ℓ a o (.num j)}
    Uniform (post ℓ a o) s (probe ℓ a) {input ℓ a o (.num i)} ∧
    Uniform (post ℓ a o) s (probe ℓ a) {input ℓ a o (.num j)} ∧
    Pointwise (post ℓ a o) s (probe ℓ a) P ∧ ¬ Uniform (post ℓ a o) s (probe ℓ a) P :=
  Proofs.counterexample different allowed ℓ a s

/-- Exact boundary for the two numerical contents with explicit
tokens and no held levels. In particular the initial top ceiling
permits the probe itself as a common witness. -/
theorem uniform_iff (different : i ≠ j) (m : WithTop ℕ) (ℓ a : ℕ) (s : Finset ℕ) :
    Uniform (post ℓ a (.obs m ∅)) s (probe ℓ a)
      ({input ℓ a (.obs m ∅) (.num i)} ∪ {input ℓ a (.obs m ∅) (.num j)}) ↔ 0 < m :=
  Proofs.uniform_iff different m ℓ a s

end
end SSA.Pool.SameToken.Example
