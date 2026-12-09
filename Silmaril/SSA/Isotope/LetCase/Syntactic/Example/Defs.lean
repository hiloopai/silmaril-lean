module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Defs

/-! # The LetCase coin theory and two native syntactic homs -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.CoinExample

open CategoryTheory
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

/-- The LetCase coin theory `inl () ⊑ flip ()`. -/
def caseFlip : LocallyNameless.TypedRelation Empty Coin (Ty Empty) :=
  fun _ a b A => a = .inl .unit ∧ b = .op .flip .unit ∧ A = C2

abbrev U : Obj (Ty Empty) Coin false := ⟨Silmaril.unit⟩
abbrev V2 : Obj (Ty Empty) Coin false := ⟨C2⟩

/-- `x : unit ⊢ inl ()`. -/
def inlHom : U ⟶ V2 := Quotient.mk _ ⟨.inl .unit, .inl .unit⟩

/-- `x : unit ⊢ flip ()`. -/
def flipHom : U ⟶ V2 := Quotient.mk _ ⟨.op .flip .unit, .op .unit⟩

end Silmaril.Isotope.LetCase.Syntactic.CoinExample
