module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Import
public import Silmaril.Logic.Lem.Recursion.Spine.Elaborate

/-! # Typed recursive list bindings used by the literal and the verifier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Literal
open Core Recursion.Spine

inductive Op where
  | append | reverse
  deriving DecidableEq

def Op.name : Op → String
  | .append => "++"
  | .reverse => "reverseAppend"

abbrev elt : Ty 1 := .param 0
abbrev ty := binary elt
abbrev scheme : Scheme := ⟨1, ty⟩

def expected {α : Type} (d : Op) (xs ys : List α) : List α :=
  match d with
  | .append => xs ++ ys
  | .reverse => xs.reverse ++ ys

def solution {D : TypeModel} (d : Op) : @Model D (decl ty)
  | _, .fresh, _ => expected d

variable {F : Fragment}

def ident {n l} {Γ : Ctx n l} (t : Ty n) (c : F.Const ⟨n, t⟩) : Term F Γ t :=
  (Ref.mk ⟨n, t⟩ c Ty.param).term t.subst_id

abbrev stepScope := ((stepCtx elt).push elt.list).push elt.list

def binaryArms (d : Op)
    (recCall : Term (F.sum (decl ty)) stepScope ty)
    (cons : Term (F.sum (decl ty)) stepScope Cons.scheme.body) : Arms F elt ty :=
  ⟨.here _, .lam (.lam (.var 0)), .lam (.lam (match d with
    | .append => .app (.app cons (.var 3)) (.app (.app recCall (.var 2)) (.var 0))
    | .reverse => .app (.app recCall (.var 2)) (.app (.app cons (.var 3)) (.var 0))))⟩

def armsIn (d : Op) (c : F.Const Cons.scheme) : Arms F elt ty :=
  binaryArms d (self ty) (ident Cons.scheme.body (.inl c))

end Silmaril.Logic.Lem.Library.Lists.Inline.Literal
