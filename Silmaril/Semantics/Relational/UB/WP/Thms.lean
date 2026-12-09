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

/-- Fail closed: `⊤` has no nonempty-success WP. -/
@[simp] theorem nonemptyWp_top : ¬ nonemptyWp Q ⊤ := id

@[simp] theorem nonemptyWp_pure (a : α) : nonemptyWp Q (pure a) ↔ Q a := by
  simp [nonemptyWp, pure, defined]

@[simp] theorem nonemptyWp_bot : ¬ nonemptyWp Q ⊥ := fun h => Set.not_nonempty_empty h.1

theorem nonemptyWp_iff_wp_and_ne_bot (x : Catastrophic α) : nonemptyWp Q x ↔ wp Q x ∧ x ≠ ⊥ :=
  Proofs.Relational.UB.Catastrophic.nonemptyWp_iff_wp_and_ne_bot x

theorem wp_of_nonemptyWp {x : Catastrophic α} (h : nonemptyWp Q x) : wp Q x :=
  ((nonemptyWp_iff_wp_and_ne_bot x).mp h).1

/-- The exact flat condition for a bind: every reached stage is safe and satisfies the
postcondition, but only *some* reached continuation needs a result. -/
theorem nonemptyWp_bind_iff (x : Catastrophic α) (k : α → Catastrophic β) (Q : β → Prop) :
    nonemptyWp Q (bind x k) ↔
      wp (fun a => wp Q (k a)) x ∧ ∃ a ∈ x.forget, (k a).forget.Nonempty :=
  Proofs.Relational.UB.Catastrophic.nonemptyWp_bind_iff x k Q

/-- The staged rule: the per-branch premise gives flat nonempty success of the bind. -/
theorem nonemptyWp_bind_of_staged {x : Catastrophic α} {k : α → Catastrophic β} {Q : β → Prop}
    (h : stagedNonemptyWp Q x k) : nonemptyWp Q (bind x k) :=
  Proofs.Relational.UB.Catastrophic.nonemptyWp_bind_of_staged h

/-- The staged premise is not necessary: a bind can have a nonempty aggregate while one reached
continuation has no result. -/
theorem nonemptyWp_bind_not_staged :
    ∃ (x : Catastrophic Bool) (k : Bool → Catastrophic Unit),
      nonemptyWp (fun _ => True) (bind x k) ∧ ¬ stagedNonemptyWp (fun _ => True) x k :=
  Proofs.Relational.UB.Catastrophic.nonemptyWp_bind_not_staged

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

theorem nonemptyTriple_bind {P : σ → Prop} {f : σ → Catastrophic τ} {g : τ → Catastrophic υ}
    {R : τ → Prop} {Q : υ → Prop} (tf : NonemptyTriple P f R) (tg : NonemptyTriple R g Q) :
    NonemptyTriple P (fun s => bind (f s) g) Q :=
  fun s h => nonemptyWp_bind_of_staged (Proofs.Relational.UB.Catastrophic.nonemptyWp_mono tg (tf s h))

/-- The flat triple of a bind does not give the staged premises: here the first stage has a
result (`false`) whose continuation has none, yet the composite `NonemptyTriple` holds. -/
theorem nonemptyTriple_bind_not_staged :
    ∃ (f : Unit → Catastrophic Bool) (g : Bool → Catastrophic Unit),
      NonemptyTriple (fun _ => True) (fun s => bind (f s) g) (fun _ => True) ∧
        ¬ NonemptyTriple (fun _ => True) f (fun a => nonemptyWp (fun _ => True) (g a)) :=
  let ⟨x, k, h, n⟩ := nonemptyWp_bind_not_staged
  ⟨fun _ => x, k, fun _ _ => h, fun t => n (t () trivial)⟩

theorem nonemptyTriple_pure (f : σ → τ) (Q : τ → Prop) :
    NonemptyTriple (Q ∘ f) (fun s => pure (f s)) Q :=
  fun _ h => (nonemptyWp_pure _).mpr h

theorem triple_of_nonemptyTriple {P : σ → Prop} {f : σ → Catastrophic τ} {Q : τ → Prop}
    (t : NonemptyTriple P f Q) : Triple P f Q :=
  fun s h => wp_of_nonemptyWp (t s h)

end Catastrophic

end Silmaril.Relational.UB
