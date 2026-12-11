module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Terms
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # A second list recursion on the empty slice of a first list -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
open Core

variable {F : Fragment} {n : Nat} {a b t : Ty n}

/-- First use the right tail as the decreasing argument. Then recheck
the same term with the *left* argument fixed at the empty list. -/
def empty (L : Hom Lists.fragment F) (a b t : Ty n) : Context F a t (stepCtx b) ((stepCtx b).push t) :=
  ⟨(Lists.nil a).map (L.comp Hom.left), Directives.Inline.shift _ t, .var 0⟩

structure Checked (L : Hom Lists.fragment F) (left : Focus a t) (e : Arms F b t) where
  fold : Compiled e
  stays : ∃ u, Uses left (empty L a b t) e.cons u none

def compare (ids : F.SymbolEq) : Compare F n := fun x y => do
  let ⟨h⟩ ← Directives.Linker.sameSyntaxWith ids x.erase y.erase
  return ⟨Term.erase_injective h⟩

def check (ids : F.SymbolEq) (L : Hom Lists.fragment F) (left : Focus a t) (e : Arms F b t) :
    Option (Checked L left e) := do
  let q ← compile e
  let eq := ids.sum (Elaboration.Single.symbolEq ⟨n,t⟩)
  let ⟨u, none, h⟩ ← projectWith left (compare eq) (empty L a b t) e.cons | none
  return ⟨q, u, h⟩

/-- The recursive name may be used in either arm of this list test. -/
def dispatch (D : Hom Data.fragment F) (L : Hom Lists.fragment F) (e : Arms F b t) :
    Term (F.sum (decl t)) Fin.elim0 t :=
  dispatchAt (D.comp Hom.left) (L.comp Hom.left) e.pos e.nil (.lam (.lam e.cons))

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
