module

public import Silmaril.Logic.Lem.Standard.Variant.Thms
public import Silmaril.Logic.Lem.Recursion.Ranked.Equality

/-! # Core certificate for the checked Function_extra.THE_spec -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.TheSpec
open Core Elaboration Library.Structural

abbrev arg : Ty 1 := .param 0
abbrev opt := Ty.named Maybe.head Datatype.Adapter.anchor (fun _ => arg)
abbrev justScheme : Scheme := ⟨1, .arr arg (.named Maybe.head Datatype.Adapter.anchor .param)⟩

variable {D : TypeModel} {F : Fragment} {M : @Model D F}
  (L : Sugar.Library M) (Q : Sugar.Full M) {d : Nat} {Γ : Ctx 1 d}

def describe (c : F.Const Description.sourceScheme) : Term F Γ (.arr (.arr arg .bool) opt) :=
  .global ⟨_, c, fun _ => arg⟩

def just (c : F.Const justScheme) : Term F Γ (.arr arg opt) :=
  .global ⟨_, c, fun _ => arg⟩

/-- Unrestricted binders compiled by the pattern matcher have a constant
successful test and the neutral Boolean as the unused branch. -/
def every {a : Ty 1} (b : Term F (Γ.push a) .bool) : Term F Γ .bool :=
  .app (Q.all a) (.lam (Pattern.branch L.data (.bool true) b (.bool true)))

abbrev cmp := Library.Basic.cmpTy opt

/-- The actual first projection of the two-method Maybe instance. -/
def comparison : Term F Γ cmp :=
  let eq : Term F Γ cmp := .lam (L.singleton (.full Q) (.var 0))
  let ne : Term F Γ cmp := .lam (.lam (L.neg (.app (L.singleton (.full Q) (.var 1)) (.var 0))))
  let tail := lem_app% ((Data.pair cmp .bool).map L.data.hom) [ne, .bool true]
  let dict := lem_app% ((Data.pair cmp (cmp.prod .bool)).map L.data.hom) [eq, tail]
  .app ((Data.fst cmp (cmp.prod .bool)).map L.data.hom) dict

def matrix (c : F.Const Description.sourceScheme) (j : F.Const justScheme) : Term F Γ .bool :=
  every L Q (a := .arr arg .bool) (every L Q (a := arg)
    (lem_app% (L.binary .equiv) [
      lem_app% (comparison L Q) [.app (describe c) (.var 1), .app (just j) (.var 0)],
      lem_app% (L.binary .conj) [.app (.var 1) (.var 0),
        every L Q (a := arg) (lem_app% (L.binary .imp) [
          .app (.var 2) (.var 0), .app (L.singleton (.full Q) (.var 1)) (.var 0)])]]))

def site : Job → Bool
  | .install s ⟨_, .spec _ none _⟩ pub => decide (s.path = ["Function_extra"] ∧ pub = Description.publication)
  | _ => false

open Directives Recursion.Ranked

/-- Four passes expose the instance, its replacement and the Leibniz
comparison. Each expansion uses a saved definition with a runtime equation. -/
def expand (w : World) {n d} {Γ : Ctx n d} {a : Ty n} (v : Term w.frag Γ a) :=
  let f := Inline.expand (savedRules w).templates (Γ := Γ) (a := a)
  f (f (f (f v)))

def key : Key := ["Function_extra", "THE_spec"]

end Silmaril.Logic.Lem.Standard.TheSpec
