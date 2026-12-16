module

public import Silmaril.SSA.LexicalReflection.Consequences.Thms

/-! Lexical reflection on mutual recursion and the boundary of its domain. -/

@[expose] public section

namespace SSA.LexicalReflection.Examples

open LexEquations

/-- Two labels of the same type cycle indefinitely. There are no external exits. -/
def cycle (S : Sig) : Rgn S [] [] :=
  .wh [.unit, .unit] (.br .z .unit) fun _ x => match x with
    | .z => .br (.s .z) (.var .z)
    | .s .z => .br .z (.var .z)

theorem cycle_paper (S : Sig) : IsPaper (cycle S) :=
  ⟨trivial, fun _ x => match x with | .z => trivial | .s .z => trivial⟩

theorem cycle_unary (S : Sig) :
    Unary (unary (cycle S)) ∧ RegionEq (unary (cycle S)) (cycle S) :=
  ⟨unary_shape _, unary_eq _ (cycle_paper S)⟩

theorem cycle_readback (S : Sig) : RegionEq (readback (cycle S).tr) (cycle S) :=
  readback_tr _ (cycle_paper S)

/-- An arbitrary effectful instruction before a jump to the older of two
exits with the same parameter type. -/
def older {S : Sig} (f : S.EOp) : Rgn S [S.esrc f] [S.etrg f, S.etrg f] :=
  .let_ (.eop f (.var .z)) (.br (.s .z) (.var .z))

theorem older_roundTrip {S : Sig} (f : S.EOp) : RegionEq (recover (older f).tr) (older f) :=
  recover_tr _ ⟨⟨fun h => Fragment.noConfusion h, trivial⟩, trivial⟩

/-- Even an expression loop that immediately returns is outside the paper grammar. -/
def expressionLoop (S : Sig) : Rgn S [] [.unit] :=
  .let_ (.iter .unit (.inl .unit)) (.br .z (.var .z))

theorem outside_paper (S : Sig) :
    Rgn.Eqv (expressionLoop S) (expressionLoop S) ∧
      ¬ RegionEq (expressionLoop S) (expressionLoop S) :=
  ⟨.refl _, fun h => Fragment.noConfusion h.endpoints.1.1⟩

/-- The quoting theorem lets a λ_iter computation unfold once using
only lexical region rules, even if the body itself contains loops. -/
example {S : Sig} {Γ : Ctx S} {A B : S.Ty}
    (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    RegionEq (quote (.iter a b))
      (quote (.let_ a (.case b (.var .z) (.iter (.var .z) b.wk₁₂)))) :=
  quote_eqv (.iter_beta a b)

end SSA.LexicalReflection.Examples
