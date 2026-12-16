module

public import Silmaril.SSA.MixedDerivations.Stage.Thms
public import Silmaril.SSA.MixedDerivations.ReadOnly.Thms

/-! Use Neel Krishnaswami's world and pool directly. -/

public section
namespace Silmaril.SSA.MixedDerivations.Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

local instance worldPart : SepAlg (Atomic.APart ℕ Unit threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (Atomic.APart ℕ Unit threads.Fml)).toSepAlg

/-- World for the derived region, at the standard sorts. -/
theorem atomic_world (d : ℕ) (v : Val ℕ) :
    ∃ w, Atomic.AGoodW (meaning threads.sem) app
      (fun _ => resultSet (target.at (inputs d v)) Obs.none) (fun _ => ∅)
      emp (names d v) (start threads actions replies (program.den (inputs d v)))
      (Views.init (view d v)) (owned d v).1.1 w (owned d v) := by
  erw [← good_eq]
  exact good d v

example (d : ℕ) (v : Val ℕ) :
    ¬ RPoolFaults (Atomic.machW ℕ Unit)
      (start threads actions replies (program.den (inputs d v)), Views.init (view d v))
      (owned d v).1.1 := (good d v).not_faults

example (d : ℕ) (v : Val ℕ) (avoid : Finset ℕ) :
    ∃ l : ℕ, l ∉ avoid ∧ l ≠ d ∧
      RPoolExitsV (Atomic.machW ℕ Unit)
        (start threads actions replies (program.den (inputs d v)), Views.init (view d v))
        (owned d v).1.1 {l} l ((view d v).set l 1)
        (wr (owned d v).1.1 l 1 Nat.zero_lt_one v (view d v)) :=
  exits d v avoid

end Silmaril.SSA.MixedDerivations.Allocation
