module

public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Complete.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Complete.TermModel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/EncDec.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The interpretation of λ_iter in its term model (completeness of λ_iter, stage 3, first part)

`Syn.interp S : Interp S (Syn.K S)` interprets the signature in the term model: a base type
denotes itself, a pure instruction `p` denotes the class of `p x` and an effectful instruction
`f` the class of `f x`.

The object `(Syn.interp S).ty A` denoted by a type `A` is `A` again, but only up to a
propositional equation proved by induction on `A` (`Ty.interp` recurses on `A`).  No term is
transported along that equation.  Instead:

* `Syn.enc A : A ⊢ Syn.ty A` and `Syn.dec A : Syn.ty A ⊢ A` are pure terms defined by recursion
  on `A` (the variable at base types, `1` and `0`; componentwise at products and sums);
  `Syn.dec_enc` and `Syn.enc_dec` show them mutually inverse up to provable equality.
* `Syn.proj x` is the projection of a context `Syn.ctx Γ = (Syn.interp S).ctx Γ` to its variable
  `x`; `Syn.unpackAt d` is the substitution that sends each variable `x` of `Γ` to
  `dec (proj x)⟨d⟩`, for a pure term `d` of type `Syn.ctx Γ`; `Syn.pack Γ` is the tuple of the
  (encoded) variables of `Γ`.
* `Syn.den a d` is `let y = a[unpackAt d]; enc y`: the term `a` with its context packed into the
  value `d`.  The key lemma (`SSA/Complete/Complete.lean`) says that `a` denotes the class of
  `Syn.den a p`, for `p` the variable.
-/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

/-- In the term model a base type denotes itself. -/
@[reducible]
def base (S : Sig) : S.Base → Syn S := fun X => (Ty.base X : S.Ty)

/-- The object of `Syn S` denoted by a type.  It is the type itself, up to a propositional
equation that is not used. -/
abbrev ty (A : S.Ty) : Syn S := A.interp (base S)

/-- `enc A : A ⊢ Syn.ty A`. -/
def enc : (A : S.Ty) → Tm S .pure [A] (ty A)
  | .base _ => .var .z
  | .unit => .var .z
  | .prod A B => .pair ((enc A).inst (pr₁ (.var .z))) ((enc B).inst (pr₂ (.var .z)))
  | .zero => .var .z
  | .sum A B => .case (.var .z) (.inl ((enc A).inst (.var .z))) (.inr ((enc B).inst (.var .z)))

/-- `dec A : Syn.ty A ⊢ A`. -/
def dec : (A : S.Ty) → Tm S .pure [ty A] A
  | .base _ => .var .z
  | .unit => .var .z
  | .prod A B => .pair ((dec A).inst (pr₁ (.var .z))) ((dec B).inst (pr₂ (.var .z)))
  | .zero => .var .z
  | .sum A B => .case (.var .z) (.inl ((dec A).inst (.var .z))) (.inr ((dec B).inst (.var .z)))

/-! ## The interpretation -/

/-- The interpretation of the signature in the term model: a base type denotes itself, a pure
instruction `p` denotes the class of `enc (p (dec x))` and an effectful instruction `f` the class
of `let y = f (dec x); enc y`. -/
@[reducible]
def interp (S : Sig) : Interp S (K S) where
  base := base S
  pop p := mk ((enc (S.ptrg p)).inst (.pop p (dec (S.psrc p))))
  eop f := kmk ((enc (S.etrg f)).app (.eop f (dec (S.esrc f)).up))

/-- The object of `Syn S` denoted by a context. -/
abbrev ctx (Γ : Ctx S) : Syn S := (interp S).ctx Γ

/-- The projection of a context to one of its variables, as a term. -/
def proj : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → Tm S .pure [ctx Γ] (ty A)
  | _ :: _, _, .z => pr₂ (.var .z)
  | _ :: _, _, .s x => (proj x).inst (pr₁ (.var .z))

/-- The substitution that unpacks a context from a value `d` of the product type `Syn.ctx Γ`:
the variable `x` goes to `dec (proj x)⟨d⟩`. -/
def unpackAt {Γ Γ' : Ctx S} (d : Tm S .pure Γ' (ctx Γ)) : Subst Γ Γ' :=
  fun _ x => (dec _).inst ((proj x).inst d)

/-- The tuple of the encoded variables of a context. -/
def pack : (Γ : Ctx S) → Tm S .pure Γ (ctx Γ)
  | [] => .unit
  | A :: Γ => .pair (pack Γ).wk ((enc A).inst (.var .z))

/-! ## A term with its context packed into one value -/

/-- `den a d` is `let y = a[unpackAt d]; enc y`: the term `a`, with its free variables read off
the value `d` of the product type `Syn.ctx Γ` and its result encoded. -/
def den {Γ Γ' : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) (d : Tm S .pure Γ' (ctx Γ)) :
    Tm S .imp Γ' (ty A) :=
  (enc A).app (a.subst (unpackAt d))

end Syn

end SSA
