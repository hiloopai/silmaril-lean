module

public import Silmaril.SSA.Krishnaswami.Lex.Lets.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Subst.Thms

/-! Neel Krishnaswami, *λ_SSA, ordinary SSA, and the label calculus*, §§2.3 and 2.6. -/

@[expose] public section

namespace SSA.Rgn

/-- A label map as a substitution. Each branch forwards its argument unchanged. -/
def LSubst.ofRen {S : Sig} {Γ K K' : Ctx S} (ρ : Ren K K') : LSubst S Γ K K' :=
  fun _ x => .br (ρ x) (.var .z)

end SSA.Rgn
