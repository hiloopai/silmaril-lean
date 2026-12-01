module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Uniformity.Denotation.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms

/-! # Native packing and model soundness for the instruction-free uniformity closure

The rule covers every square in this quotient whose state arrow has a
representative that returns an instruction-free term. To obtain the law for the full structural
value category, one needs the coverage hypothesis of
`Uniformity.structuralUniformity_of_coverage` for a sound choice of state maps.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity

open Paper.Extension.Singleton (packedBoundArrow_eq_iff)
open Paper.Extension.Singleton.StructuralValues (IncludesUnitEta)
open Paper.Extension.Singleton.Uniformity (closed instructionFree_value)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)
  {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}

namespace Presentation

variable {pe} (p : Presentation (τ := τ) (Φ := Φ) pe)

/-- Include all equations of the joined contextual presentation. -/
theorem of_joined (h : WithBoundEntryEta.Eqv pe Γ r s L) : p.Eqv Γ r s L :=
  closed.contextual (h.mapSeed fun h => Or.inl (p.includesJoined h))

theorem includesUnitEta : IncludesUnitEta p.Eqv :=
  fun h => by
    cases h
    exact p.of_joined (.extra (.br rfl .unit) (.br rfl (.var rfl))
      (WithBoundEntryEta.includesUnitEta pe .unit))

end Presentation

/-- Every joined equation is a derivation in the opt-in closure. -/
theorem of_joined (h : WithBoundEntryEta.Eqv pe Γ r s L) : Eqv pe Γ r s L :=
  (Presentation.joined pe).of_joined h

theorem includesUnitEta : IncludesUnitEta (Eqv (τ := τ) (Φ := Φ) pe) :=
  (Presentation.joined pe).includesUnitEta

/-- Equality of packed arrows is exactly the new native equation. -/
theorem pack_eq_iff (hr : HasType Γ r L) (hs : HasType Γ s L) :
    pack pe hr = pack pe hs ↔ Eqv pe Γ r s L :=
  (packedBoundArrow_eq_iff (Eqv (Φ := Φ) pe) (fun h => by cases h with
    | reentry R he hb => exact of_joined pe ((Paper.WithBoundEntryEta.reentry R he hb).mapSeed Or.inr)) hr hs).trans
    (Paper.Extension.Singleton.Uniformity.eqv_iff hr hs)

/-- The closure is sound for the same locally small coherent shared-tensor,
central-unit strong Elgot Freyd models as the joined presentation. -/
theorem valid_of_eqv (h : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) : Valid hr hs :=
  fun J _ _ M _ _ shared => Paper.Extension.Singleton.Uniformity.sound J M shared
    (WithBoundEntryEta.seedDenotes pe J M shared) (instructionFree_value J M shared) h hr hs

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
