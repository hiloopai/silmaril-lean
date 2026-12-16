module

public import Silmaril.SSA.SSAClosure.Semantics.Defs
import Silmaril.Proofs.SSA.SSAClosure.Dispatch

/-! # Correct execution of typed higher-order SSA by ordinary SSA -/

public section

namespace SSA.Closure

open Schema

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (I : Runtime M)

theorem capture_eval (E : Ctx M.sig) (ρ : Ren E Γ) (γ : I.ctx Γ) :
    I.model.interpP (capture E ρ).tm γ = I.pack E (I.model.ren ρ γ) :=
  Proofs.capture_eval I E ρ γ

theorem unpack_eval (E : Ctx M.sig) (v : Tm M.sig .pure Γ (frame E)) (γ : I.ctx Γ) :
    I.model.subst (unpack E v) γ = I.locals E (I.model.interpP v γ) :=
  Proofs.unpack_eval I E v γ

theorem Body.step_iff (b : Body M R Γ) (γ : I.ctx Γ) (v : Outcome I R) :
    outcomes I R v ∈ I.model.interp b.step γ ↔ v ∈ b.eval I γ :=
  Proofs.step_iff I b γ v

/-- One step preserves and reflects both returns and dynamic tail calls.
In particular, the result is independent of the ambient caller context Δ. -/
theorem Program.dispatch_iff (P : Program M Γ R) {Δ : Ctx M.sig} (δ : I.ctx Δ)
    (c : Call M I.ground) (z : Outcome I R) :
    outcomes I R z ∈ I.model.interp (dispatch M.sites P.block) (δ, c.encode) ↔ z ∈ P.next I c :=
  Proofs.dispatch_iff I P δ c z

end SSA.Closure
