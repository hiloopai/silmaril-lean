module

/-! State-independent continuation rules. Keep the original namespace for compatibility. -/

@[expose] public section
namespace Silmaril.X86.Stencils.HexLoop

/-! ## Continuation triples -/

/-- `Triple K P Q`: from every state satisfying `P`, the goal `K` holds provided it holds at
every state satisfying `Q`. -/
def Triple {σ : Type _} (K : σ → Prop) (P Q : σ → Prop) : Prop :=
  ∀ s, P s → (∀ t, Q t → K t) → K s

variable {σ : Type _} {K : σ → Prop}

theorem Triple.refl (P : σ → Prop) : Triple K P P := fun _ hp k => k _ hp

theorem Triple.seq {P Q R : σ → Prop} (h₁ : Triple K P Q) (h₂ : Triple K Q R) :
    Triple K P R :=
  fun s hp k => h₁ s hp fun t hq => h₂ t hq k

theorem Triple.mono {P P' Q Q' : σ → Prop} (h : Triple K P Q) (hp : ∀ s, P' s → P s)
    (hq : ∀ s, Q s → Q' s) : Triple K P' Q' :=
  fun s h' k => h s (hp s h') fun t ht => k t (hq t ht)

/-- A run-style segment ("from `P`, `R` reaches `Q`") is a triple for every goal of the form
"`R` reaches `G`", when `R` is transitive. -/
theorem Triple.ofRuns {R : σ → σ → Prop} (trans : ∀ a b c, R a b → R b c → R a c)
    {G : σ → Prop} {P Q : σ → Prop} (h : ∀ s, P s → ∃ t, R s t ∧ Q t) :
    Triple (fun s => ∃ u, R s u ∧ G u) P Q := by
  intro s hp k
  obtain ⟨t, hst, hq⟩ := h s hp
  obtain ⟨u, htu, hg⟩ := k t hq
  exact ⟨u, trans _ _ _ hst htu, hg⟩

end Silmaril.X86.Stencils.HexLoop
