module

public import Silmaril.SSA.NativeEquations.Exits
public import Silmaril.SSA.Krishnaswami.Lex.RulesUni.Thms

/-! # A lexical loop returning to a chosen exit in Neel Krishnaswami's SSA -/

@[expose] public section

namespace SSA.NativeEquations

variable {S : Sig} {Γ L : Ctx S} {A B : S.Ty}

/-- Evaluate the initializer once. The block takes its state in slot zero.
Left goes to the shifted outward exit. Right goes to local label zero. -/
def loopCFG (x : Var L B) (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) : Rgn S Γ L :=
  .let_ a (.wh [A] (.br .z (.var .z)) (Rgn.Blocks.one
    (.case b.wk₁ (.br (.s x) (.var .z)) (.br .z (.var .z)))))

end SSA.NativeEquations
