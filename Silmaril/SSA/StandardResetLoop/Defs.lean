module

public import Silmaril.SSA.StandardReset.Thms
public import Silmaril.SSA.ResetReflection.Thms

/-!
# Two precise resets with the same framed domain

New Silmaril construction for **Neel Krishnaswami**, *ssa-v2*, base
§§4.1, 4.9 and theory §5.5. See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

/-- The broader assertion has a fourth alternative with a 2 at the
first vertex. All original alternatives contain only 0 and 1. -/
def extra (a b : ℕ) : W := (Heap.single a (.num 2)).set b (.num 1)

/-- Keep the first vertex occupied so the additional alternative cannot
fit. The edge opposite that vertex still fits. -/
def held : Assn I (U :: ctx) where
  sat γ := {Heap.single γ.1.1.1.2 (.num 0)}
  smul_mem := by
    rintro π ⟨⟨⟨⟨_, a⟩, b⟩, c⟩, _⟩ _ rfl
    rw [Heap.smul_single]; rfl

def extraEdge : Assn I (U :: ctx) where
  sat γ := {w | γ.1.1.1.2 ≠ γ.1.1.2 ∧ w = extra γ.1.1.1.2 γ.1.1.2}
  smul_mem := by
    rintro π ⟨⟨⟨⟨_, a⟩, b⟩, c⟩, _⟩ _ ⟨ne, rfl⟩
    refine ⟨π.injective.ne ne, ?_⟩
    unfold extra; rw [Heap.smul_set, Heap.smul_single]; rfl

def wide := triangle.or extraEdge

abbrev L : sig.LTy := .arr U
abbrev header := inv held wide
abbrev exits := header.prod header

/-- Reset the smaller assertion on every trip around the back edge. -/
def body : RTm I ctx (.prod L L) (.lab L) := hv triangle (.snd .stoup)
def modified := onBack wide body

def loop : RTm I ctx L (.lab L) := .fix .stoup body

end SSA.StandardResetLoop
