module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.RC11.Forward

public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

/-- Forward primitive edges and the raw RF/co rank law yield forward named
relations; without active SC or synchronization the actual checks all pass. -/
theorem acceptsForward {n : Nat} {η : Env n} (h : ForwardInputs η) :
    program.evalChecks η = .ok [true,true,true,true,true] := acceptsForwardProof h

theorem hbOfSb {n : Nat} {η : Env n} {a b : Fin n} (aa : η.active a = true) (ab : η.active b = true)
    (sb : (matrix η "sb").Holds a b) : (matrix η "hb").Holds a b := hbOfSbProof aa ab sb

/-- Ordering active external pairs suffices for the race observation,
independently of whether the ordinary checks pass. -/
theorem raceEmpty {n : Nat} {η : Env n}
    (ordered : ∀ {a b}, η.active a = true → η.active b = true → η.rel .ext a b = true →
      (matrix η "hb").Holds a b ∨ (matrix η "hb").Holds b a) :
    matrix η "race" = fun _ _ => false := raceEmptyProof ordered

/-- The pinned report separates ordinary consistency and the `race` UB
observation. HB ordering of active external pairs suffices even before the
report's visibility mask. -/
theorem acceptsRaceFree {n : Nat} {η : Env n} (h : ForwardInputs η)
    (ordered : ∀ {a b}, η.active a = true → η.active b = true → η.rel .ext a b = true →
      (matrix η "hb").Holds a b ∨ (matrix η "hb").Holds b a) :
    ∃ r, program.run η = .ok r ∧ r.consistent = true ∧ r.ub = [("race",[])] :=
  acceptsRaceFreeProof h ordered

end Silmaril.Cerberus.Bmc.Cat.RC11
