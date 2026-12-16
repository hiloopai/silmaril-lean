module

public import Silmaril.SSA.LexicalReflection.Singleton.Thms

/-! Reconstruct the original ordered exits after quotation. -/

@[expose] public section

namespace SSA.LexicalReflection

variable {S : Sig} {Γ L : Ctx S}

/-- Send every exit to its tag at a single return label. -/
def packed (r : Rgn S Γ L) : Rgn S Γ [Tag L] := r.lsubst (pack L .z)

/-- Quote the decoded λ_lab region and restore the original exit interface. -/
def recover (u : Reg S Γ (lty L)) : Rgn S Γ L :=
  bindR (quote u.D) (dispatch L (Rgn.LSubst.ofRen (Ren.id L)))

end SSA.LexicalReflection
