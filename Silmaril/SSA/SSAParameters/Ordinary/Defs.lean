module

public import Silmaril.SSA.SSAParameters.Strengthen.Defs
public import Silmaril.SSA.SSAParameters.Prune.Defs
public import Silmaril.SSA.SSANesting.Lexical.Thms

/-! Apply the local rewrites throughout an ordinary SSA program via its lexical derivation. -/

@[expose] public section

namespace SSA.Parameters

variable {S : Sig} {Γ L : Ctx S}

/-- Work from the leaves up so uses in nested blocks count, even if the block
that binds the parameter does not read it in its own terminator. -/
def trim {Γ L : Ctx S} : Rgn S Γ L → Rgn S Γ L
  | .br x a => .br x a
  | .let_ a r => .let_ a (trim r)
  | .letpair a r => .letpair a (trim r)
  | .case a r s => .case a (trim r) (trim s)
  | .wh _ r W => eliminate (trim r) (fun _ x => trim (W x))

/-- Simplify known tags, trim parameters, strictify, then prune and renest
using the exact flat jump and variable interfaces. -/
noncomputable def normalize (n : Nat) (r : Rgn S Γ L) : Ord.SRgn S Γ L :=
  (trim (simplify n r)).strict.renest

end SSA.Parameters
