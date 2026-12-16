module

public import Silmaril.SSA.Krishnaswami.Lex.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms

/-!
# Comparing native equations with Neel Krishnaswami's inherited equality

New Silmaril work on *ssa-v2*, `notes/ssa.md` §5 item 3 and
`notes/lambda-iter-and-eec.md` §7 item 1. See `NOTICES/KrishnaswamiSSA`
for attribution and the source revision.
-/

@[expose] public section

namespace SSA.NativeEquations

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty}

/-- Sequence the entire computation before sending its value to the chosen exit. -/
def send (x : Var L A) (a : Tm S .imp Γ A) : Rgn S Γ L :=
  .let_ a (.br x (.var .z))

/-- Keep the instruction carrier and endpoints, treating every request as effectful. -/
def requests {B : Type} (E : Type) (src trg : E → Ty B) : Sig where
  Base := B
  POp := Empty
  EOp := E
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc := src
  etrg := trg

end SSA.NativeEquations
