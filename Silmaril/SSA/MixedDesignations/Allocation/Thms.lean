module

public import Silmaril.SSA.MixedDesignations.Allocation.Defs
public import Silmaril.SSA.MixedDesignations.Effects.Thms
public import Silmaril.SSA.MixedDesignations.Policy.Thms
public import Silmaril.SSA.MixedDesignations.Thms
public import Silmaril.SSA.MixedDerivations.ReadOnly.Thms
import Silmaril.Proofs.SSA.MixedDesignations.Allocation

public section
namespace Silmaril.SSA.MixedDesignations.Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Designated.Ref
open MixedDerivations.Allocation (ctx actions replies app inputs view names owned rules)
open scoped ProdAlg

local instance : SepAlg (Atomic.APart ℕ Unit threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (Atomic.APart ℕ Unit threads.Fml)).toSepAlg

theorem compatible : Compatible threads actions app specs :=
  Proofs.SSA.MixedDesignations.Allocation.compatible

theorem pre_eq (γ : interp.env ctx) : pre.sat γ = MixedDerivations.Allocation.pre.sat γ := rfl

theorem target_eq (γ : interp.env ctx) :
    target.at γ = MixedDerivations.Allocation.target.at γ := rfl

/-- Equality of the whole annotated tree, including the ghost probe. -/
theorem den_eq (γ : interp.env ctx) :
    program.den γ = MixedDerivations.Allocation.program.den γ :=
  Proofs.SSA.MixedDesignations.Allocation.den_eq γ

/-- Allocate, observe a separate heap entry with the protocol share
in the frame, then return the new address. No read-only rule is used. -/
theorem derived (E : CEffAlg threads) (μ : Mode) :
    CDerOn specs E laws rules (.reg μ target program pre (grade E)) :=
  Proofs.SSA.MixedDesignations.Allocation.derived E μ

/-- The designated derivation gives a mixed world for every input. -/
theorem good (d : ℕ) (v : Val ℕ) :
    MixedDerivations.Starts (packThreads threads) actions app replies (target.at (inputs d v))
      (names d v) (view d v) (program.den (inputs d v)) Obs.none emp (owned d v) :=
  Proofs.SSA.MixedDesignations.Allocation.good d v

/-- Transport the successful physical run through the tree equality. -/
theorem exits (d : ℕ) (v : Val ℕ) (avoid : Finset ℕ) :
    ∃ l : ℕ, l ∉ avoid ∧ l ≠ d ∧
      RPoolExitsV (Atomic.machW ℕ Unit)
        (MixedDerivations.start (packThreads threads) actions replies (program.den (inputs d v)),
          Views.init (view d v))
        (owned d v).1.1 {l} l ((view d v).set l 1)
        (wr (owned d v).1.1 l 1 Nat.zero_lt_one v (view d v)) := by
  erw [den_eq]
  exact MixedDerivations.Allocation.exits d v avoid

/-- The orbit condition for unrestricted rules excludes read-only
classification of the returning program, and hence of its allocation. -/
theorem program_not_ro (E : CEffAlg threads)
    (hr : ReadCheck threads actions app specs E laws (fun _ _ => True)) :
    ¬ E.pred .ro (grade E) :=
  Proofs.SSA.MixedDesignations.Allocation.program_not_ro E hr

theorem allocation_not_ro (E : CEffAlg threads)
    (hr : ReadCheck threads actions app specs E laws (fun _ _ => True)) :
    ¬ E.pred .ro (E.act (Γ := ctx) (.inr .allocAt) (.var .z)) :=
  fun h => program_not_ro E hr
    (E.pred_seq_mk _ _ _ h (E.pred_seq_mk _ _ _ E.ro_observe (E.pred_one _)))

/-- Reindexing preserves even a mistaken grade. Machine compatibility
alone cannot justify unrestricted invariant strengthening. -/
theorem incompatible_grade :
    ∃ E : CEffAlg threads, E.pred .ro (grade E) ∧
      ¬ ReadCheck threads actions app specs E laws (fun _ _ => True) := by
  obtain ⟨E, h, _⟩ := MixedDerivations.Allocation.read_only_counterexample .part
  exact ⟨indexEffects E, h, fun hr => program_not_ro _ hr h⟩

end Silmaril.SSA.MixedDesignations.Allocation
