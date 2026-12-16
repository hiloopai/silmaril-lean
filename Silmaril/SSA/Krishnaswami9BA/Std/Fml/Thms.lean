module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Eff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16}

theorem numT_ren {Δ : Ctx sigD16} (n : ℕ) (ρ : Ren Γ Δ) : (numTD16 n).ren ρ = numTD16 n := rfl

/-- The value of a term over the computational variables of a context given as a list, as a
logical term: the same term.  `Tm.lg` is computed: the renaming goes to the variables, and there
the inclusion of the computational variables is computed. -/
macro "lg_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    simp only [Tm.lg, Tm.ren, numT_ren] $[$loc]?
    try (simp only [Comp.incl, Comp.all9BA, Ren.lift] $[$loc]?)))

end

end Std

end SSA
