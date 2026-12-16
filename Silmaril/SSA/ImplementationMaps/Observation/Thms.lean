module

public import Silmaril.SSA.ImplementationMaps.Observation.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Strict

/-! # Blocked runs and total correctness under action implementation -/

public section

namespace SSA.Ref.ImplementationMaps

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {a : S.Act} {c d : Tree S.R X} {w v : W}

theorem strict_some {O} : (strict M).step a w = some O ↔ M.step a w = some O ∧ O.Nonempty :=
  Proofs.strict_some

theorem strict_step {B} : (strict M).Step c w B d v ↔ M.Step c w B d v :=
  Proofs.strict_step

theorem strict_reaches : (strict M).Reaches c w d v ↔ M.Reaches c w d v :=
  Proofs.strict_reaches

theorem strict_faults : (strict M).Faults c w ↔ M.Faults c w ∨ M.Blocked c w :=
  Proofs.strict_faults

theorem strict_out (he : M.Equivariant) (hi : M.NoInvent) {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hf : ¬ (strict M).Faults c w) :
    (strict M).out c w = M.out c w :=
  Proofs.strict_out he hi hs hf

end SSA.Ref.ImplementationMaps
