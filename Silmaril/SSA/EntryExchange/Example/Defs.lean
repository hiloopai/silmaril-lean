module

public import Silmaril.SSA.EntryExchange.Thms
public import Silmaril.SSA.WitnessPackets.Names.Thms

/-! Domains with a common numeric cell and conflicting private footprints. -/

@[expose] public noncomputable section
namespace SSA.EntryExchange.Example

open Ref SSA.Std

abbrev Loc : sig.Ty := .base .loc
abbrev Word : sig.Ty := .base .val

/-- The common cell at k holds any number r. At b there is a number n. -/
def two (k b r n : ℕ) : Heap ℕ := (Heap.single b (.num n)).set k (.num r)

/-- The address argument differs from the sole ambient address. Nothing
requires it to be the address of the private cell. -/
def side (n : ℕ) : Assn (model ℕ) [Loc, Loc] where
  sat δ := {w | δ.2 ≠ δ.1.2 ∧ ∃ b r, b ≠ δ.1.2 ∧ w = two δ.1.2 b r n}
  smul_mem := by
    rintro π ⟨⟨_, k⟩, x⟩ _ ⟨ne, b, r, h, rfl⟩
    refine ⟨fun a => ne (π.injective a), π b, r, fun a => h (π.injective a), ?_⟩
    simp only [two, Heap.smul_set, Heap.smul_single, Val.smul_num]; rfl

/-- A single existential premise, with arbitrarily many numeric witnesses. -/
def family : Assn (model ℕ) [Loc, Word, Loc] where
  sat δ := {w | ∃ n, δ.1.2 = Val.num n ∧ w ∈ (side n).sat (δ.1.1, δ.2)}
  smul_mem := by
    rintro π ⟨⟨γ, y⟩, x⟩ w ⟨n, rfl, h⟩
    exact ⟨n, rfl, (side n).smul_mem π (γ, x) w h⟩

end SSA.EntryExchange.Example
