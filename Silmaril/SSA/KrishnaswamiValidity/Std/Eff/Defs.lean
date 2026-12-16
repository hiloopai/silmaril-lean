module

public import Silmaril.SSA.Krishnaswami9BA.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffGens.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA.Std.Graded

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The same three predicates and generator table as in the bundled algebra. -/
noncomputable def eff : Ref.Graded.CEffAlg (thrD16 𝔸) := (eff9BA 𝔸).graded

variable {𝔸}

theorem eff_fx {Γ : Ctx sigD16} (ε : (eff 𝔸).E Γ) : (eff 𝔸).fx ε = ε := rfl

end SSA.Std.Graded
