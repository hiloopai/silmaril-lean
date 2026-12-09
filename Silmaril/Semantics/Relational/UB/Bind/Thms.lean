module

public import Silmaril.Semantics.Relational.UB.Bind.Defs
public import Silmaril.Semantics.Relational.UB.Thms
import Silmaril.Proofs.Semantics.Relational.UB.Bind

/-!
# Laws of catastrophic sequencing

Unit, associativity and monotonicity of `Catastrophic.bind`, its exact `⊤` discriminant, the
ordinary results of a non-`⊤` bind, the empty and full first stages, the embedding of the
ordinary powerset bind, and the characterization of `join`. `Explicit.collapse_bind` says
that collapse turns explicit sequencing into catastrophic sequencing.
-/

public section

namespace Silmaril.Relational.UB

variable {α β γ Reason : Type*}

namespace Catastrophic

@[simp] theorem bind_top (k : α → Catastrophic β) : bind ⊤ k = ⊤ := rfl

/-- A reached `⊤` continuation makes the whole bind `⊤`. -/
theorem bind_defined_of_top {s : Set α} {k : α → Catastrophic β} (h : ∃ a ∈ s, k a = ⊤) :
    bind (defined s) k = ⊤ :=
  Proofs.Relational.UB.Catastrophic.bind_coe_of_top h

/-- Without a reached `⊤`, bind is the union of the reached ordinary result sets. -/
theorem bind_defined_of_ne_top {s : Set α} {k : α → Catastrophic β} (h : ∀ a ∈ s, k a ≠ ⊤) :
    bind (defined s) k = defined (⋃ a ∈ s, (k a).forget) :=
  Proofs.Relational.UB.Catastrophic.bind_coe_of_ne_top h

/-- The exact `⊤` discriminant. `forget ⊤ = univ`, so the right disjunct reads "some
recorded result reaches a `⊤` continuation". -/
theorem bind_eq_top_iff (x : Catastrophic α) (k : α → Catastrophic β) :
    bind x k = ⊤ ↔ x = ⊤ ∨ ∃ a ∈ x.forget, k a = ⊤ :=
  Proofs.Relational.UB.Catastrophic.bind_eq_top_iff x k

theorem forget_bind_of_ne_top {x : Catastrophic α} {k : α → Catastrophic β}
    (h : bind x k ≠ ⊤) : (bind x k).forget = ⋃ a ∈ x.forget, (k a).forget :=
  Proofs.Relational.UB.Catastrophic.forget_bind_of_ne_top h

theorem defined_forget {x : Catastrophic α} (h : x ≠ ⊤) : defined x.forget = x :=
  Proofs.Relational.UB.Catastrophic.defined_forget h

/-- The empty first stage reaches no continuation, even when every continuation is `⊤`. -/
@[simp] theorem bind_empty (k : α → Catastrophic β) : bind (defined ∅) k = defined ∅ := by
  rw [bind_defined_of_ne_top (by simp)]; simp

@[simp] theorem bind_bot (k : α → Catastrophic β) : bind ⊥ k = ⊥ := bind_empty k

/-- The full defined first stage reaches every continuation. -/
theorem bind_univ_eq_top_iff (k : α → Catastrophic β) :
    bind (defined Set.univ) k = ⊤ ↔ ∃ a, k a = ⊤ := by
  rw [bind_eq_top_iff, forget_defined]; simp [defined]

/-- Defined continuations give the ordinary powerset bind. -/
theorem bind_defined_defined (s : Set α) (f : α → Set β) :
    bind (defined s) (fun a => defined (f a)) = defined (⋃ a ∈ s, f a) :=
  Proofs.Relational.UB.Catastrophic.bind_defined_defined s f

/-- Only continuations at recorded results matter. -/
theorem bind_congr {s : Set α} {k l : α → Catastrophic β} (h : ∀ a ∈ s, k a = l a) :
    bind (defined s) k = bind (defined s) l :=
  Proofs.Relational.UB.Catastrophic.bind_congr h

@[simp] theorem pure_bind (a : α) (k : α → Catastrophic β) : bind (pure a) k = k a :=
  Proofs.Relational.UB.Catastrophic.pure_bind a k

@[simp] theorem bind_pure (x : Catastrophic α) : bind x pure = x :=
  Proofs.Relational.UB.Catastrophic.bind_pure x

theorem bind_assoc (x : Catastrophic α) (f : α → Catastrophic β) (g : β → Catastrophic γ) :
    bind (bind x f) g = bind x (fun a => bind (f a) g) :=
  Proofs.Relational.UB.Catastrophic.bind_assoc x f g

/-- Bind is monotone in both arguments, so refinement is preserved by sequencing. -/
theorem bind_mono {x y : Catastrophic α} {k l : α → Catastrophic β} (hxy : x ≤ y)
    (hkl : ∀ a, k a ≤ l a) : bind x k ≤ bind y l :=
  Proofs.Relational.UB.Catastrophic.bind_mono hxy hkl

@[simp] theorem pure_ne_top (a : α) : pure a ≠ ⊤ := WithTop.coe_ne_top

theorem pure_injective : Function.Injective (pure (α := α)) := fun _ _ h =>
  Set.singleton_injective (WithTop.coe_injective h)

theorem join_eq_top_iff (x : Catastrophic (Catastrophic α)) :
    join x = ⊤ ↔ x = ⊤ ∨ ⊤ ∈ x.forget := by
  simp [join, bind_eq_top_iff]

theorem forget_join_of_ne_top {x : Catastrophic (Catastrophic α)} (h : join x ≠ ⊤) :
    (join x).forget = ⋃ y ∈ x.forget, y.forget :=
  forget_bind_of_ne_top h

@[simp] theorem join_pure (x : Catastrophic α) : join (pure x) = x := pure_bind x id

@[simp] theorem join_map_pure (x : Catastrophic α) : join (map pure x) = x := by
  rw [join, map, bind_assoc]; simp

/-- Bind factors as `map` followed by `join`. -/
theorem bind_eq_join_map (x : Catastrophic α) (k : α → Catastrophic β) :
    bind x k = join (map k x) := by
  rw [join, map, bind_assoc]; simp

theorem map_defined (f : α → β) (s : Set α) : map f (defined s) = defined (f '' s) := by
  change bind (defined s) (fun a => defined {f a}) = _
  rw [bind_defined_defined]; congr 1; ext; simp [eq_comm]

end Catastrophic

namespace Explicit

@[simp] theorem results_bind (x : Explicit α Reason) (k : α → Explicit β Reason) :
    (x.bind k).results = ⋃ a ∈ x.results, (k a).results := rfl

@[simp] theorem reasons_bind (x : Explicit α Reason) (k : α → Explicit β Reason) :
    (x.bind k).reasons = x.reasons ∪ ⋃ a ∈ x.results, (k a).reasons := rfl

/-- Collapse respects sequencing: a possible reason in the first stage or in any reached
continuation becomes `⊤`. -/
theorem collapse_bind (x : Explicit α Reason) (k : α → Explicit β Reason) :
    (x.bind k).collapse = Catastrophic.bind x.collapse (fun a => (k a).collapse) :=
  Proofs.Relational.UB.Explicit.collapse_bind x k

end Explicit

end Silmaril.Relational.UB
