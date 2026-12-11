module

/-! State-independent continuation rules. Keep the original namespace for compatibility. -/

@[expose] public section
namespace Silmaril.X86.Stencils.HexLoop

/-! ## Continuation triples -/

/-- `Triple K P Q`: from every state satisfying `P`, the goal `K` holds provided it holds at
every state satisfying `Q`. -/
def Triple {σ : Type _} (K : σ → Prop) (P Q : σ → Prop) : Prop :=
  ∀ s, P s → (∀ t, Q t → K t) → K s

end Silmaril.X86.Stencils.HexLoop

namespace Silmaril.Semantics.Continuation
export Silmaril.X86.Stencils.HexLoop (Triple)
end Silmaril.Semantics.Continuation
