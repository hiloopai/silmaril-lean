module

public import Silmaril.Logic.HOL4.Thms
public import Silmaril.Logic.Institution.Theory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Discrete.Basic

@[expose] public section

/-! # HOL4 constant signatures, sentences and models -/

namespace Silmaril.Logic.HOL4

open CategoryTheory Institution

variable {O : TypeOps} {S T : Signature O}

instance : Preorder (Signature O) where
  le S T := ∀ q s, S.lookup q = some s → T.lookup q = some s
  le_refl _ _ _ h := h
  le_trans _ _ _ h g q s hs := g q s (h q s hs)

/-- Transport a term along inclusion of declarations. -/
def Term.map (h : S ≤ T) {n : Nat} {Γ : List (Ty O n)} {A : Ty O n} :
    Term S Γ A → Term T Γ A
  | .var v => .var v
  | .const c hc => .const c (h _ _ hc)
  | .app f x => .app (f.map h) (x.map h)
  | .lam B t => .lam B (t.map h)
  | .bool b => .bool b
  | .eq x y => .eq (x.map h) (y.map h)
  | .choice p => .choice (p.map h)

def Model.reduct (h : S ≤ T) (M : Model T) : Model S :=
  ⟨M.families, fun q s hs => M.value q s (h q s hs)⟩

/-- Satisfaction in Lean. A schematic assertion is a set of closed instances. -/
def room (S : Signature O) : Room.{0, 1, 1} where
  Sen := Sentence S
  Mod := Cat.of (Discrete (Model S))
  Sat M t := t.closed M.as = true

/-- The sorted HOL room for the ambient symbols, with the repository's
consequence judgment quantifying over *all* free-variable assignments. -/
def kernelRoom (O : TypeOps) : Room.{0, 1, 1} where
  Sen := HOL.BoolTm (HOL.emptyBound : HOL.BoundCtx (Symbol O) 0)
  Mod := Cat.of (Discrete (KernelModel O))
  Sat K t := @HOL.Entails _ _ K.as.families.toHOL K.as.terms _ HOL.emptyBound [] t.tm

end Silmaril.Logic.HOL4
