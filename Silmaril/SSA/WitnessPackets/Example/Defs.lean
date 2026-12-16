module

public import Silmaril.SSA.WitnessPackets.Names.Thms
public import Silmaril.SSA.RecordBasis.Example.Thms

/-! Two compatible heap footprints requiring opposite tags. -/

@[expose] public noncomputable section

namespace SSA.WitnessPackets.Example

open Ref Nom SSA.Std RecordBasis.Example

/-- Either tag carries one address. Neither tag may name the argument. -/
abbrev Witness : sig.Ty := .sum Loc Loc

/-- The same unobservable branch conflict as `RecordBasis.Example.no_selector`.
The premise is a single label equation in this witness context. -/
def tagged : Assn (model ℕ) [Loc, Witness] where
  sat δ := match δ.1.2 with
    | .inl k => {w | k ≠ δ.2 ∧ w ∈ (RecordBasis.Example.cell 0).sat ((), δ.2)}
    | .inr k => {w | k ≠ δ.2 ∧ w ∈ (RecordBasis.Example.cell 1).sat ((), δ.2)}
  smul_mem π δ w h := by
    rcases δ with ⟨⟨γ, k | k⟩, x⟩
    · exact ⟨fun e => h.1 (π.injective e), (RecordBasis.Example.cell 0).smul_mem π ((), x) w h.2⟩
    · exact ⟨fun e => h.1 (π.injective e), (RecordBasis.Example.cell 1).smul_mem π ((), x) w h.2⟩

end SSA.WitnessPackets.Example
