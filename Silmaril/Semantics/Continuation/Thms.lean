module

public import Silmaril.Semantics.Continuation.Defs

public section
namespace Silmaril.X86.Stencils.HexLoop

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
    Triple (fun s => ∃ u, R s u ∧ G u) P Q := fun s hp k => by
  obtain ⟨t, hst, hq⟩ := h s hp
  obtain ⟨u, htu, hg⟩ := k t hq
  exact ⟨u, trans _ _ _ hst htu, hg⟩

end Silmaril.X86.Stencils.HexLoop

namespace Silmaril.Semantics.Continuation
namespace Triple
export Silmaril.X86.Stencils.HexLoop.Triple (refl seq mono ofRuns)
end Triple
end Silmaril.Semantics.Continuation
