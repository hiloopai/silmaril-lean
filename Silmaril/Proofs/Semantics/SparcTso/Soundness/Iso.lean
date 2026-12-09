module

public import Silmaril.Semantics.SparcTso.Soundness.Defs

/-!
# TSO-consistency is invariant under isomorphism

Def. 2.3 is stated for a concrete pomset; the paper identifies isomorphic pomsets. An
order `<_T` that is TSO-consistent with `P` transports along an isomorphism `P ≅ Q`
to an order on `Q` that is TSO-consistent with `Q` from the same initial state.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe u u' v w

variable {Loc : Type v} {Val : Type w}

section Transport

variable {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)} (e : Iso P Q)

theorem iso_lt_iff (a b : Q.E) : Q.lt a b ↔ P.lt (e.toEquiv.symm a) (e.toEquiv.symm b) := by
  have := e.lt_iff (e.toEquiv.symm a) (e.toEquiv.symm b)
  simpa using this

theorem iso_label (a : Q.E) : Q.label a = P.label (e.toEquiv.symm a) := by
  have := e.label_eq (e.toEquiv.symm a)
  simpa using this

theorem iso_le_iff (a b : Q.E) : Q.le a b ↔ P.le (e.toEquiv.symm a) (e.toEquiv.symm b) := by
  unfold Pomset.le
  rw [iso_lt_iff e, e.toEquiv.symm.injective.eq_iff]

theorem iso_incomparable_iff (a b : Q.E) :
    Q.Incomparable a b ↔ P.Incomparable (e.toEquiv.symm a) (e.toEquiv.symm b) := by
  unfold Pomset.Incomparable
  rw [iso_le_iff e, iso_le_iff e]

theorem iso_tle_iff (T : P.E → P.E → Prop) (a b : Q.E) :
    TLe Q (isoOrder e T) a b ↔ TLe P T (e.toEquiv.symm a) (e.toEquiv.symm b) := by
  unfold TLe isoOrder
  rw [e.toEquiv.symm.injective.eq_iff]

/-- Def. 2.3 transports along isomorphisms. -/
theorem TsoConsistent.iso {T : P.E → P.E → Prop} {σ : Loc → Option Val}
    (h : TsoConsistent P T σ) : TsoConsistent Q (isoOrder e T) σ := by
  have hsurj : ∀ a : P.E, ∃ b : Q.E, e.toEquiv.symm b = a :=
    fun a => ⟨e.toEquiv a, by simp⟩
  refine ⟨fun a => h.irrefl _, fun h₁ h₂ => h.trans h₁ h₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w w' hw hw' hne
    rw [iso_label e] at hw hw'
    exact h.ordering _ _ hw hw' (fun heq => hne (e.toEquiv.symm.injective heq))
  · intro r x v hr
    rw [iso_label e] at hr
    rcases h.value _ x v hr with ⟨w, hw, h₁, h₂, h₃⟩ | ⟨w, hw, h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · left
      obtain ⟨b, rfl⟩ := hsurj w
      refine ⟨b, by rw [iso_label e]; exact hw, (iso_tle_iff e T _ _).2 h₁, ?_, ?_⟩
      · intro w' hw' hle
        rw [iso_label e] at hw'
        exact h₂ _ hw' ((iso_tle_iff e T _ _).1 hle)
      · intro w' hw' hle
        rw [iso_label e] at hw'
        exact (iso_tle_iff e T _ _).2 (h₃ _ hw' ((iso_le_iff e _ _).1 hle))
    · right; left
      obtain ⟨b, rfl⟩ := hsurj w
      refine ⟨b, by rw [iso_label e]; exact hw, (iso_le_iff e _ _).2 h₁, ?_, h₃⟩
      intro w' hw' hle hlt
      rw [iso_label e] at hw'
      exact h₂ _ hw' ((iso_le_iff e _ _).1 hle) ((iso_lt_iff e _ _).1 hlt)
    · right; right
      refine ⟨?_, ?_, h₃⟩
      · intro w' hw' hle
        rw [iso_label e] at hw'
        exact h₁ _ hw' ((iso_tle_iff e T _ _).1 hle)
      · intro w' hw' hle
        rw [iso_label e] at hw'
        exact h₂ _ hw' ((iso_le_iff e _ _).1 hle)
  · intro r a hr hlt
    rw [iso_label e] at hr
    exact h.loadOp _ _ hr ((iso_lt_iff e _ _).1 hlt)
  · intro w w' hw hw' hlt
    rw [iso_label e] at hw hw'
    exact h.storeStore _ _ hw hw' ((iso_lt_iff e _ _).1 hlt)
  · intro a₁ a₂ a₃ h₂ h₃ hinc
    exact h.fork _ _ _ ((iso_lt_iff e _ _).1 h₂) ((iso_lt_iff e _ _).1 h₃)
      ((iso_incomparable_iff e _ _).1 hinc)
  · intro a₁ a₂ a₃ h₁ h₂ hinc
    exact h.join _ _ _ ((iso_lt_iff e _ _).1 h₁) ((iso_lt_iff e _ _).1 h₂)
      ((iso_incomparable_iff e _ _).1 hinc)

end Transport

end Silmaril.Proofs.Semantics.SparcTso.Soundness
