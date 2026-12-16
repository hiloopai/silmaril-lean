module

public import Silmaril.SSA.Krishnaswami.Lex.RulesFix.Thms

/-! Parameterizing a reachable subset of recursive entries by a smaller program. -/

@[expose] public section

namespace SSA.Parameters

variable {S : Sig} {Γ L N M : Ctx S}

/-- Each specialized entry maps to an original label and a pure encoding of its argument.
The image may omit labels or cover the same label several times. -/
abbrev Encoding (S : Sig) (Γ N M : Ctx S) :=
  ∀ ⦃A : S.Ty⦄, Var N A → Σ B, Var M B × Tm S .pure (A :: Γ) B

namespace Encoding

def send (e : Encoding S Γ N M) : Rgn.LSubst S Γ N (M ++ L) :=
  fun _ x => .br (e x).2.1.appL (e x).2.2

def jumps (e : Encoding S Γ N M) : Rgn.LSubst S Γ (N ++ L) (M ++ L) :=
  Rgn.LSubst.ext M e.send

/-- Enter the original block with the encoded parameter. -/
def enter (e : Encoding S Γ N M) (W : Blocks S Γ L M) : Rgn.LSubst S Γ N (M ++ L) :=
  fun _ x => .let_ (e x).2.2 ((W (e x).2.1).ren Ren.wk.lift)

end Encoding

end SSA.Parameters
