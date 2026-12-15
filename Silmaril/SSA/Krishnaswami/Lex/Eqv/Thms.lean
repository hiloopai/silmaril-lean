module

public import Silmaril.SSA.Krishnaswami.Lex.Eqv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Eqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Eqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K K' L : Ctx S}

/-- The translation commutes with renaming of value variables. -/
theorem tr_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) : (r.ren ρ).tr = r.tr.ren ρ :=
  proof_tr_ren r ρ

/-- (E2)(c), ssa.md §2.3: renaming the labels of a region is a restriction of the stoup.
Weakening and reordering of the label context are instances. -/
theorem tr_lren (r : Rgn S Γ K) (ρ : Ren K K') :
    LEqv (r.lren ρ).tr (r.tr.ssubst (rstr ρ .stoup)) :=
  proof_tr_lren r ρ

end Rgn

end SSA
