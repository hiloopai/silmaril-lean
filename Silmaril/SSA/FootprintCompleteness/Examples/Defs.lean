module

public import Silmaril.SSA.FootprintCompleteness.Dispatch.Defs

/-! Programs and assertions for Neel Krishnaswami’s C2 in the standard model. -/

@[expose] public section

namespace SSA.FootprintCompleteness.Example

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

abbrev exits : sig.LTy := .prod (.arr (.base .loc)) (.arr (.base .loc))
abbrev inputs : Ctx sig := [.sum .unit .unit, .base .val]

/-- Numeric inputs request a positive heap size with no uniform upper bound. -/
def size : Val N → ℕ
  | .num k => k + 1
  | .name _ => 1

/-- The heap size is constrained exactly. The empty heap is always excluded. -/
noncomputable def sized : Assn (model N) inputs where
  sat γ := {h | h.dom.card = size γ.1.2}
  smul_mem π γ h he := by
    change (π • h).dom.card = size (π • γ.1.2)
    rw [Heap.smul_dom, Finset.card_map, he]
    cases γ.1.2 <;> rfl

/-- Return the freshly allocated cell at the chosen exit. -/
noncomputable def cell (flag : PUnit ⊕ PUnit) : Assn (model N) (.base .loc :: inputs) where
  sat δ := {h | δ.1.2 = flag ∧ h = Heap.single δ.2 (.num 0)}
  smul_mem π δ _ h := by
    change π • δ.1.2 = flag ∧ _
    rw [h.1, h.2]
    exact ⟨by cases flag <;> rfl, Heap.smul_single π _ _⟩

/-- The two exits demand different tags. -/
noncomputable def boundary : LTyR (model N) inputs exits :=
  .prod (.arr _ (cell (.inl .unit)) .one) (.arr _ (cell (.inr .unit)) .none)

/-- Allocate once outside the case split. -/
def before : Reg sig inputs (.arr exits.erase) :=
  .op .alloc (.pop (S := sig) (.num 0) .unit)
    (.case (.var (.s .z)) (.app .stoup (.inl (.var (.s .z)))) (.app .stoup (.inr (.var (.s .z)))))

/-- Allocate in the selected branch. -/
def after : Reg sig inputs (.arr exits.erase) :=
  .case (.var .z)
    (.op .alloc (.pop (S := sig) (.num 0) .unit) (.app .stoup (.inl (.var .z))))
    (.op .alloc (.pop (S := sig) (.num 0) .unit) (.app .stoup (.inr (.var .z))))

/-- The size tests below use the same two programs and exit specifications
for every cutoff. Only the precondition varies. -/
abbrev unitExits : sig.LTy := .prod (.arr .unit) (.arr .unit)

/-- All left inputs are admissible. Right inputs require more than `k` cells. -/
def threshold (k : ℕ) : Assn (model N) inputs where
  sat γ := {w | γ.2 = .inl .unit ∨ k < w.dom.card}
  smul_mem π γ w h := by
    rcases h with hl | hr
    · left
      change π • γ.2 = Sum.inl PUnit.unit
      rw [hl]
      rfl
    · exact Or.inr (by simpa using hr)

/-- Both tagged exits accept every heap. -/
noncomputable def units : LTyR (model N) inputs unitExits :=
  .prod (.arr .unit .top .none) (.arr .unit .top .none)

/-- Always select the first exit. -/
def alwaysLeft : Reg sig inputs (.arr unitExits.erase) := .app .stoup (.inl .unit)

/-- Select the exit indicated by the input. -/
def byFlag : Reg sig inputs (.arr unitExits.erase) := .app .stoup (.var .z)

end SSA.FootprintCompleteness.Example
