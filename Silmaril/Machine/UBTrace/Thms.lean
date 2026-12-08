module

public import Silmaril.Machine.UBTrace.Defs

/-! # Properties of the UB-aware trace forgetful functor

Five verified properties of `UBBeh.forget`:

1. `UBBeh.forget_ubFree_iff` — **Erasure identity**: on UB-free behaviors the
   forgetful map does not add any continuation beyond the exact events of each
   completed or diverging run.
2. `UBRun.ubAfter_empty_eq_univ` — **Empty-prefix UB = unrestricted behavior**:
   `ubAfter []` maps to every possible continuation.
3. `UBRun.ubAfter_prefix_fixed` — **Suffix (not prefix) freedom**: a continuation
   in the image of `ubAfter pfx` must start with `pfx`; only the suffix after
   `pfx` is free.
4. `UBBeh.forget_mono` — **Monotonicity**: the forgetful map is monotone with
   respect to set inclusion.
5. `UBForgetFunctor` + `UBForgetFunctor_map_id` + `UBForgetFunctor_map_comp`
   — **Functoriality**: the forgetful map is a Mathlib `CategoryTheory.Functor`
   between the preorder categories
   `(Set (UBRun Event), ⊆) ⥤ (Set (Continuation Event), ⊆)`.

## Memory API: concrete Kleisli no-UB WP

`ubReadByte_WP_noUB` and `ubReadByte_toContinuations_of_defined` connect the
abstract `WP_noUB` predicate to the concrete `Machine.Memory` reader:
- The WP for no-UB of `ubReadByte m` at address `addr` is exactly
  `Memory.locationDefined m addr` (address in domain).
- When UB-free, erasure is exact: `{.finite [b]}` for the unique byte.
-/

@[expose] public section

namespace Silmaril.Machine.UBTrace

open Set CategoryTheory

universe u

variable {Event : Type u}

/-! ## Theorem 1: Erasure identity on UB-free behavior -/

/-- **Erasure identity.**  If `B` is UB-free, every continuation in `B.forget`
is the *exact* completion of some run in `B`: either the finite event list of a
`complete` run, or the infinite stream of an `infinite` run.  No spurious
extensions are introduced.

This confirms that `forget` is the identity in terms of information content when
there is no UB to expand. -/
theorem UBBeh.forget_ubFree_iff {B : UBBeh Event} (hfree : B.ubFree)
    (c : Continuation Event) :
    c ∈ B.forget ↔
    (∃ evs, .complete evs ∈ B ∧ c = .finite evs) ∨
    (∃ str, .infinite str ∈ B ∧ c = .infinite str) := by
  simp only [UBBeh.forget, Set.mem_iUnion]
  constructor
  · rintro ⟨r, hrB, hcr⟩
    have hnoub := hfree r hrB
    match r with
    | .complete evs =>
      -- hcr : c ∈ {.finite evs}, i.e. c = .finite evs by definition
      exact Or.inl ⟨evs, hrB, hcr⟩
    | .infinite str =>
      -- hcr : c ∈ {.infinite str}, i.e. c = .infinite str by definition
      exact Or.inr ⟨str, hrB, hcr⟩
    | .ubAfter _ =>
      -- hnoub : ¬ True — contradiction
      exact absurd trivial hnoub
  · rintro (⟨evs, hr, rfl⟩ | ⟨str, hr, rfl⟩)
    · exact ⟨.complete evs, hr, rfl⟩
    · exact ⟨.infinite str, hr, rfl⟩

/-! ## Theorem 2: Empty-prefix UB = unrestricted behavior -/

/-- **Empty-prefix UB = unrestricted.**  A run that hits UB immediately (after
observing the empty prefix) can continue as *any* possible continuation.
Both finite continuations and infinite continuations are admissible. -/
theorem UBRun.ubAfter_empty_eq_univ :
    (UBRun.ubAfter ([] : List Event)).toContinuations = Set.univ := by
  ext c
  constructor
  · intro; exact Set.mem_univ _
  · intro _
    -- (ubAfter []).toContinuations reduces definitionally to this union:
    show c ∈ ({c | ∃ sfx : List Event, c = .finite ([] ++ sfx)} ∪
              {c | ∃ str : Nat → Event, c = .infinite str ∧ UBRun.streamHasPrefix [] str})
    match c with
    | .finite sfx =>
      left
      exact ⟨sfx, by simp⟩
    | .infinite str =>
      right
      exact ⟨str, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩

/-! ## Theorem 3: Suffix (not prefix) freedom -/

/-- **Suffix freedom.**  For a UB run with prefix `pfx`, every continuation in
the forgetful image has `pfx` as an *exact* prefix — the prefix is completely
fixed.  Freedom applies only to the *suffix* following `pfx`.

This is the pointwise statement on a single `ubAfter` run; the lifted version
on behavior sets follows immediately from monotonicity. -/
theorem UBRun.ubAfter_prefix_fixed (pfx : List Event)
    {c : Continuation Event}
    (hc : c ∈ (UBRun.ubAfter pfx).toContinuations) :
    (∃ sfx : List Event, c = .finite (pfx ++ sfx)) ∨
    (∃ str : Nat → Event, c = .infinite str ∧ UBRun.streamHasPrefix pfx str) :=
  hc

/-! ## Theorem 4: Monotonicity -/

/-- **Monotonicity.**  The forgetful functor is monotone with respect to set
inclusion on behavior sets: a larger set of runs implies a larger (or equal)
set of possible continuations.  This is the morphism map of the forgetful
functor. -/
theorem UBBeh.forget_mono {B B' : UBBeh Event} (h : B ⊆ B') :
    B.forget ⊆ B'.forget := by
  intro c hc
  simp only [UBBeh.forget, Set.mem_iUnion] at hc ⊢
  obtain ⟨r, hrB, hcr⟩ := hc
  exact ⟨r, h hrB, hcr⟩

/-! ## Theorem 5: Functoriality -/

/-- **The forgetful functor.**  `UBBeh.forget` is a `CategoryTheory.Functor`
between the preorder categories `(Set (UBRun Event), ⊆)` and
`(Set (Continuation Event), ⊆)`.

Arrow direction: a morphism `A ⟶ B` in a preorder category is a proof that
`A ≤ B` (here: `A ⊆ B`).  The functor sends `A ⊆ B` to `A.forget ⊆ B.forget`
via `forget_mono`.  Both `map_id` and `map_comp` follow because the morphism
hom-sets are subsingletons (`ULift (PLift Prop)`). -/
def UBForgetFunctor :
    (Set (UBRun Event) : Type u) ⥤ (Set (Continuation Event) : Type u) where
  obj := UBBeh.forget
  map h := homOfLE (UBBeh.forget_mono (leOfHom h))
  map_id  _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **Identity law.**  The functor sends the identity morphism to the identity
morphism. -/
theorem UBForgetFunctor_map_id (B : Set (UBRun Event)) :
    (UBForgetFunctor (Event := Event)).map (𝟙 B) = 𝟙 (UBBeh.forget B) :=
  UBForgetFunctor.map_id B

/-- **Composition law.**  The functor sends a composite morphism to the
composite of the mapped morphisms. -/
theorem UBForgetFunctor_map_comp
    {B₁ B₂ B₃ : Set (UBRun Event)}
    (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) :
    (UBForgetFunctor (Event := Event)).map (f ≫ g) =
    UBForgetFunctor.map f ≫ UBForgetFunctor.map g :=
  UBForgetFunctor.map_comp f g

/-! ## Concrete Kleisli no-UB WP: memory read -/

/-- **`terminalPrefix` for `ubReadByte`.**
The terminal prefix is always `some` — `ubReadByte` never diverges — but the
prefix length differs:
- `readByte? addr = some b` → `.complete [b]` → terminal prefix `some [b]`.
- `readByte? addr = none`   → `.ubAfter []`  → terminal prefix `some []`.

The correct RHS is `some ((m.readByte? addr).toList)`, which gives `some [b]`
in the success case and `some []` (the empty observed prefix before UB) in the
missing-address case.  Using `.map (fun b => [b])` would give `none` for the
missing case — wrong, because `ubReadByte` records a `some []` prefix, not the
absence of a prefix. -/
theorem ubReadByte_terminalPrefix (m : Machine.Memory) (addr : Nat) :
    (ubReadByte m addr).terminalPrefix = some ((m.readByte? addr).toList) := by
  cases h : m.readByte? addr with
  | none   => simp [ubReadByte, h, UBRun.terminalPrefix]
  | some b => simp [ubReadByte, h, UBRun.terminalPrefix]

/-- **No-UB WP for `ubReadByte` (trace-specific Kleisli form).**
The weakest precondition for UB-absence of the memory read Kleisli step is
exactly `Memory.locationDefined`: the address must be in the memory's domain.

This is a *safety* characterization, not a termination guarantee: it says
only that the read cannot hit UB, not that it returns a particular value. -/
theorem ubReadByte_WP_noUB (m : Machine.Memory) (addr : Nat) :
    WP_noUB (ubReadByte m) addr ↔ Memory.locationDefined m addr := by
  simp only [WP_noUB, NoUB, RecognizesUB.IsUB,
    ubReadByte, Memory.locationDefined]
  cases m.readByte? addr with
  | none   => simp [UBRun.isUB]
  | some _ => simp [UBRun.isUB]

/-- **Erasure exact for a defined read.**  When the address is defined and
`readByte? addr = some b`, the forgetful map of `ubReadByte` returns the
exact singleton `{.finite [b]}` — no spurious continuations are introduced.

This is the trace-specific instance of the erasure-identity property for
the concrete `Machine.Memory` Kleisli step. -/
theorem ubReadByte_toContinuations_of_defined (m : Machine.Memory) (addr : Nat)
    (hdef : Memory.locationDefined m addr) :
    ∃ b : UInt8, m.readByte? addr = some b ∧
    (ubReadByte m addr).toContinuations = {.finite [b]} := by
  cases hb : m.readByte? addr with
  | none =>
    -- Contradicts hdef: locationDefined requires isSome = true
    simp [Memory.locationDefined, hb] at hdef
  | some b =>
    exact ⟨b, rfl, by simp only [ubReadByte, hb, UBRun.toContinuations]⟩

end Silmaril.Machine.UBTrace
