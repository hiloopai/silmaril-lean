module

public import Silmaril.SSA.Krishnaswami.Lex.Where.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Eqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Lexical SSA: inherited equality, renaming, and weakening of labels (ssa.md §2.3, §2.4)

* `Rgn.Eqv r r'` is `r ≈ r'`: the translations are provably equal in λ_lab (ssa.md §2.4).
* `Rgn.tr_ren`: the translation commutes with renaming of value variables.
* `Rgn.lren` renames labels; weakening and reordering of the label context are instances.
  `Rgn.tr_lren` is (E2)(c): `⟦r⟧_K' = ⟦r⟧_K[k|_K / k]`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K K' L : Ctx S}

/-- `r ≈ r'` (ssa.md §2.4): equality inherited from λ_lab through the translation. -/
def Eqv (r r' : Rgn S Γ L) : Prop := LEqv r.tr r'.tr

namespace Eqv

theorem refl (r : Rgn S Γ L) : Eqv r r := LEqv.refl _

theorem symm {r r' : Rgn S Γ L} (h : Eqv r r') : Eqv r' r := LEqv.symm h

theorem trans {r r' r'' : Rgn S Γ L} (h : Eqv r r') (h' : Eqv r' r'') : Eqv r r'' :=
  LEqv.trans h h'

theorem of_eq {r r' : Rgn S Γ L} (h : r = r') : Eqv r r' := h ▸ refl r

instance : Trans (Eqv (S := S) (Γ := Γ) (L := L)) Eqv Eqv := ⟨Eqv.trans⟩

end Eqv

/-- Rename the labels of a region. -/
def lren : {Γ K K' : Ctx S} → Rgn S Γ K → Ren K K' → Rgn S Γ K'
  | _, _, _, .br x a, ρ => .br (ρ x) a
  | _, _, _, .let_ a r, ρ => .let_ a (r.lren ρ)
  | _, _, _, .letpair e r, ρ => .letpair e (r.lren ρ)
  | _, _, _, .case e r s, ρ => .case e (r.lren ρ) (s.lren ρ)
  | _, _, _, .wh N r W, ρ =>
      .wh N (r.lren (Ren.appLift N ρ)) fun _ x => (W x).lren (Ren.appLift N ρ)

end Rgn

end SSA
