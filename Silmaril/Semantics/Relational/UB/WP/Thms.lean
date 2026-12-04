module

public import Silmaril.Semantics.Relational.UB.WP.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Thms
import Silmaril.Proofs.Semantics.Relational.UB.WP

/-!
# Laws of the catastrophic weakest preconditions
-/

public section

namespace Silmaril.Relational.UB

namespace Catastrophic

variable {α β σ τ υ : Type*} {Q R : α → Prop}

@[simp] theorem wp_top : ¬ wp Q ⊤ := id

@[simp] theorem wp_defined (s : Set α) : wp Q (defined s) ↔ ∀ a ∈ s, Q a := Iff.rfl

/-- The unreachable (empty) outcome passes vacuously. -/
@[simp] theorem wp_bot : wp Q ⊥ := fun _ h => h.elim

@[simp] theorem wp_pure (a : α) : wp Q (pure a) ↔ Q a := by simp [pure]

theorem wp_iff (x : Catastrophic α) : wp Q x ↔ x ≠ ⊤ ∧ ∀ a ∈ x.forget, Q a :=
  Proofs.Relational.UB.Catastrophic.wp_iff x

/-- `wp` of the trivial postcondition is exactly the absence of UB. -/
theorem wp_true_iff (x : Catastrophic α) : wp (fun _ => True) x ↔ x ≠ ⊤ := by
  simp [wp_iff]

theorem wp_mono {x : Catastrophic α} (h : ∀ a, Q a → R a) : wp Q x → wp R x := by
  rw [wp_iff, wp_iff]; exact fun ⟨t, q⟩ => ⟨t, fun a ha => h a (q a ha)⟩

/-- Refinement preserves `wp`: an implementation below a verified specification is verified. -/
theorem wp_of_le {x y : Catastrophic α} (refine : x ≤ y) : wp Q y → wp Q x :=
  Proofs.Relational.UB.Catastrophic.wp_of_le refine

theorem wp_and (x : Catastrophic α) : wp (fun a => Q a ∧ R a) x ↔ wp Q x ∧ wp R x := by
  simp only [wp_iff]; exact ⟨fun ⟨t, h⟩ => ⟨⟨t, fun a ha => (h a ha).1⟩, ⟨t, fun a ha => (h a ha).2⟩⟩,
    fun ⟨⟨t, h⟩, ⟨_, h'⟩⟩ => ⟨t, fun a ha => ⟨h a ha, h' a ha⟩⟩⟩

/-- Sequencing: the WP of a bind is the WP of the first stage for the continuation's WP. -/
theorem wp_bind (x : Catastrophic α) (k : α → Catastrophic β) (Q : β → Prop) :
    wp Q (bind x k) ↔ wp (fun a => wp Q (k a)) x :=
  Proofs.Relational.UB.Catastrophic.wp_bind x k Q

theorem wp_map (f : α → β) (x : Catastrophic α) (Q : β → Prop) :
    wp Q (map f x) ↔ wp (Q ∘ f) x := by
  rw [map, wp_bind]; simp [Function.comp_def]

/-- Fail closed: `⊤` has no must-success WP. -/
@[simp] theorem mustWp_top : ¬ mustWp Q ⊤ := id

@[simp] theorem mustWp_pure (a : α) : mustWp Q (pure a) ↔ Q a := by
  simp [mustWp, pure, defined]

@[simp] theorem mustWp_bot : ¬ mustWp Q ⊥ := fun h => Set.not_nonempty_empty h.1

theorem mustWp_iff_wp_and_ne_bot (x : Catastrophic α) : mustWp Q x ↔ wp Q x ∧ x ≠ ⊥ :=
  Proofs.Relational.UB.Catastrophic.mustWp_iff_wp_and_ne_bot x

theorem wp_of_mustWp {x : Catastrophic α} (h : mustWp Q x) : wp Q x :=
  ((mustWp_iff_wp_and_ne_bot x).mp h).1

/-- The exact must-success condition of a bind: every reached stage is safe and satisfies
the postcondition, but only *some* reached continuation needs a result. -/
theorem mustWp_bind_iff (x : Catastrophic α) (k : α → Catastrophic β) (Q : β → Prop) :
    mustWp Q (bind x k) ↔
      wp (fun a => wp Q (k a)) x ∧ ∃ a ∈ x.forget, (k a).forget.Nonempty :=
  Proofs.Relational.UB.Catastrophic.mustWp_bind_iff x k Q

/-- The staged must-success rule: a nonempty first stage whose every result has a
must-success continuation. -/
theorem mustWp_bind_of_staged {x : Catastrophic α} {k : α → Catastrophic β} {Q : β → Prop}
    (h : mustWp (fun a => mustWp Q (k a)) x) : mustWp Q (bind x k) :=
  Proofs.Relational.UB.Catastrophic.mustWp_bind_of_staged h

/-- The staged rule is not necessary: a bind can succeed with a nonempty aggregate while one
reached continuation has no result. -/
theorem mustWp_bind_not_staged :
    ∃ (x : Catastrophic Bool) (k : Bool → Catastrophic Unit),
      mustWp (fun _ => True) (bind x k) ∧ ¬ mustWp (fun a => mustWp (fun _ => True) (k a)) x :=
  Proofs.Relational.UB.Catastrophic.mustWp_bind_not_staged

/-! ### Triples -/

theorem triple_iff {P : σ → Prop} {f : σ → Catastrophic τ} {Q : τ → Prop} :
    Triple P f Q ↔ ∀ s, P s → wp Q (f s) := Iff.rfl

theorem triple_consequence {P P' : σ → Prop} {f : σ → Catastrophic τ} {Q Q' : τ → Prop}
    (hP : ∀ s, P' s → P s) (t : Triple P f Q) (hQ : ∀ a, Q a → Q' a) : Triple P' f Q' :=
  fun s h => wp_mono hQ (t s (hP s h))

theorem triple_bind {P : σ → Prop} {f : σ → Catastrophic τ} {g : τ → Catastrophic υ}
    {R : τ → Prop} {Q : υ → Prop} (tf : Triple P f R) (tg : Triple R g Q) :
    Triple P (fun s => bind (f s) g) Q :=
  fun s h => (wp_bind _ _ _).mpr (wp_mono tg (tf s h))

/-- A pure function's precondition is the preimage of the postcondition. This says nothing
about the safety of the surrounding execution. -/
theorem triple_pure (f : σ → τ) (Q : τ → Prop) : Triple (Q ∘ f) (fun s => pure (f s)) Q :=
  fun _ h => (wp_pure _).mpr h

/-- The weakest triple precondition is exactly `wp`. -/
theorem triple_wp (f : σ → Catastrophic τ) (Q : τ → Prop) : Triple (fun s => wp Q (f s)) f Q :=
  fun _ h => h

theorem mustTriple_bind {P : σ → Prop} {f : σ → Catastrophic τ} {g : τ → Catastrophic υ}
    {R : τ → Prop} {Q : υ → Prop} (tf : MustTriple P f R) (tg : MustTriple R g Q) :
    MustTriple P (fun s => bind (f s) g) Q :=
  fun s h => mustWp_bind_of_staged (Proofs.Relational.UB.Catastrophic.mustWp_mono tg (tf s h))

/-- The flat triple of a bind does not give staged must-success: here the first stage has a
result (`false`) whose continuation has none, yet the composite `MustTriple` holds. -/
theorem mustTriple_bind_not_staged :
    ∃ (f : Unit → Catastrophic Bool) (g : Bool → Catastrophic Unit),
      MustTriple (fun _ => True) (fun s => bind (f s) g) (fun _ => True) ∧
        ¬ MustTriple (fun _ => True) f (fun a => mustWp (fun _ => True) (g a)) :=
  let ⟨x, k, h, n⟩ := mustWp_bind_not_staged
  ⟨fun _ => x, k, fun _ _ => h, fun t => n (t () trivial)⟩

theorem mustTriple_pure (f : σ → τ) (Q : τ → Prop) :
    MustTriple (Q ∘ f) (fun s => pure (f s)) Q :=
  fun _ h => (mustWp_pure _).mpr h

theorem triple_of_mustTriple {P : σ → Prop} {f : σ → Catastrophic τ} {Q : τ → Prop}
    (t : MustTriple P f Q) : Triple P f Q :=
  fun s h => wp_of_mustWp (t s h)

end Catastrophic

end Silmaril.Relational.UB
