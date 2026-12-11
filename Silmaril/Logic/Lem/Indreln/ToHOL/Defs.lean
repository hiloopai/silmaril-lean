module

public import Silmaril.Logic.HOL.Intrinsic
public import Silmaril.Logic.Lem.Core.ToHOL.Thms
public import Silmaril.Logic.Lem.Indreln.Compile.Defs

/-! # Sorted HOL translation

Use Core's types and signature. Replace the auxiliary Core quantifier by
a closed HOL term. Function equality at the predicate type tests truth at
every argument. The unused quantifier slot in the target signature can
have any interpretation.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.ToHOL

open Core

variable {n d : Nat} {F : Fragment}

abbrev sig (F : Fragment) (n : Nat) := Core.ToHOL.sig (Compile.language F) n

/-- Universal quantification using equality, abstraction and truth. -/
def universal {S : HOL.Signature} (A : HOL.Ty S) : HOL.Tm S d :=
  .lam (.arr A .boolTy) (.eq (.arr A .boolTy) (.bv 0) (.lam A (.bool true)))

def primitive : Ref (Compile.language F) n → HOL.Tm (sig F n) d
  | ⟨_, Sum.inr (Sum.inr .all), args⟩ =>
      universal (Core.ToHOL.ty (Compile.language F) (args 0))
  | r => .primTm r

def term {d : Nat} : Linked (Compile.language F) n d → HOL.Tm (sig F n) d
  | .var i => .bv i
  | .global r => primitive r
  | .bool b => .bool b
  | .lam a t => .lam (Core.ToHOL.ty (Compile.language F) a) (term t)
  | .app f x => .app (term f) (term x)

variable {T : TypeModel}

def model (M : Model F) (Q : Model ⟨Compile.Quantifier⟩) : Model (Compile.language F) :=
  M.sum (Data.model.sum Q)

end Silmaril.Logic.Lem.Indreln.ToHOL
