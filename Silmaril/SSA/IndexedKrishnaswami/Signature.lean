module

public import Silmaril.SSA.IndexedKrishnaswami.Defs
public import Silmaril.SSA.CalculusInstitution.Signature
public import Silmaril.SSA.IndexedProducts.Signatures

/-! # Mixed instruction profiles for Neel Krishnaswami's calculi -/

@[expose] public section

namespace SSA.Indexed

open CategoryTheory Silmaril.SSA.CalculusInstitution

variable {B C : Type} {d : Dialect} {n : Nat}

/-- Raw profiles distinguish binary, unary, nested and indexed spellings. -/
abbrev Data (d : Dialect) (B : Type) := Silmaril.SSA.IndexedProducts.Shape d B

namespace Data

def algebra (B : Type) : Silmaril.Ty.Algebra (Ty B) :=
  ⟨.prod, .unit, .sum, .zero⟩

def lower (t : Data d B) : Ty B := t.eval (algebra B) Ty.base

def quote (d : Dialect) : Ty B → Data d B
  | .base b => .atom b
  | .unit => .prod d.nil Fin.elim0
  | .zero => .sum d.nil Fin.elim0
  | .prod a b => .prod d.pair (two (quote d a) (quote d b))
  | .sum a b => .sum d.pair (two (quote d a) (quote d b))

theorem lower_quote (d : Dialect) (a : Ty B) : lower (quote d a) = a := by
  induction a with
  | prod _ _ l r => exact congrArg₂ Ty.prod l r
  | sum _ _ l r => exact congrArg₂ Ty.sum l r
  | _ => rfl

theorem substTy_product (f : B → Ty C) (A : Fin n → Ty B) :
    substTy f (product.fold A) = product.fold (fun i => substTy f (A i)) :=
  Silmaril.SSA.IndexedProducts.fold_map (substTy f) _ Ty.prod Ty.prod (fun _ _ => rfl) A

theorem substTy_sum (f : B → Ty C) (A : Fin n → Ty B) :
    substTy f (sum.fold A) = sum.fold (fun i => substTy f (A i)) :=
  Silmaril.SSA.IndexedProducts.fold_map (substTy f) _ Ty.sum Ty.sum (fun _ _ => rfl) A

theorem lower_subst (f : B → Data d C) (a : Data d B) :
    lower (a.subst f) = substTy (fun b => lower (f b)) (lower a) := by
  induction a with
  | atom _ => rfl
  | prod _ _ ih => exact (congrArg product.fold (funext ih)).trans (substTy_product _ _).symm
  | sum _ _ ih => exact (congrArg sum.fold (funext ih)).trans (substTy_sum _ _).symm

end Data

/-- Names and purity classes are the same as in `SSA.Sig`. -/
structure Profile (d : Dialect) where
  Base : Type
  POp : Type
  EOp : Type
  psrc : POp → Data d Base
  ptrg : POp → Data d Base
  esrc : EOp → Data d Base
  etrg : EOp → Data d Base

def Profile.expand (S : Profile d) : Sig :=
  ⟨S.Base, S.POp, S.EOp, Data.lower ∘ S.psrc, Data.lower ∘ S.ptrg,
    Data.lower ∘ S.esrc, Data.lower ∘ S.etrg⟩

def Profile.quote (d : Dialect) (S : Sig) : Profile d :=
  ⟨S.Base, S.POp, S.EOp, Data.quote d ∘ S.psrc, Data.quote d ∘ S.ptrg,
    Data.quote d ∘ S.esrc, Data.quote d ∘ S.etrg⟩

theorem Profile.expand_quote (d : Dialect) (S : Sig) : (quote d S).expand = S := by
  cases S
  simp only [expand, quote, Function.comp_def, Data.lower_quote]

def Profile.split (d : Dialect) : Silmaril.SSA.IndexedProducts.Split (Profile d) Sig :=
  ⟨expand, quote d, expand_quote d⟩

/-- Maps substitute arbitrary binary normal forms for base sorts. Compatibility
of all four raw profiles is checked after expansion. -/
abbrev Signature (d : Dialect) := (Profile.split d).Sign

abbrev signatureEquivalence (d : Dialect) : Signature d ≌ Sig :=
  (Profile.split d).signatureEquivalence

abbrev expansion (d : Dialect) := (signatureEquivalence d).functor

end SSA.Indexed
