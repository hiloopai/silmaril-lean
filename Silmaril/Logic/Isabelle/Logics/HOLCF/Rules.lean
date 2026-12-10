module

public import Silmaril.Logic.Isabelle.HOL.Quotation.Thms
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Signature

@[expose] public section

/-! # Structural Pure quotations of the HOLCF laws and derived rules -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open HOLLight Syntax
open HOL.Shallow.Quote (trueprop)
open scoped Isabelle.HOL.Quotation

universe u

namespace Syntax

variable {Γ : List Ty}

/-- Quotations of bound variables. Zero names the innermost binder. -/
def var {A : Ty} (wf : A.WellFormed signature.sig.tyOps) (i : Nat)
    (h : Γ[i]? = some A := by rfl) := HOLLight.Shallow.Quote.bvar.{u} i h wf

def falseProp : HOL.Shallow.Quote.{u} signature Γ (fun _ _ _ _ _ => False) :=
  ⟨.trueprop Tm.falsity, HasType.falsity, fun M ρ ν π η =>
    ((trueprop HOLLight.Shallow.Quote.falsity).holds M ρ ν π η).trans
      (iff_false_intro Carrier.not_truth_falsity)⟩

end Syntax

local infixl:75 " ⬝ " => HOLLight.Shallow.Quote.app

/-- A comparison expands to an application of the declared order predicate. -/
def Syntax.le {Γ : List Ty} {s t : HOLLight.Shallow.Term.{u} signature.sig Γ D}
    (x : HOLLight.Shallow.Quote _ _ _ s) (y : HOLLight.Shallow.Quote _ _ _ t) :=
  trueprop (below ⬝ x ⬝ y)

/-- HOLCF abbreviations expand inside the shared Isabelle quotation grammar. -/
scoped macro:max "⊥" : isaExpr => `(isaExpr| ‹Syntax.bottom›)

scoped macro:50 x:isaExpr:51 " ⊑ " y:isaExpr:51 : isaExpr =>
  `(isaExpr| ‹Syntax.below› $x $y)

scoped macro:90 f:isaExpr:90 " · " x:isaExpr:91 : isaExpr =>
  `(isaExpr| ‹Syntax.rep› $f $x)

scoped macro:3 "Λ " x:ident ". " t:isaExpr:3 : isaExpr =>
  `(isaExpr| ‹Syntax.abs› (λ$x :: ‹Syntax.D, Syntax.wfD›. $t))

scoped macro:3 &"μ" x:ident ". " t:isaExpr:3 : isaExpr =>
  `(isaExpr| ‹Syntax.fix› (Λ $x. $t))

scoped macro "chainᵢ" "(" Y:isaExpr ")" : isaExpr =>
  `(isaExpr| ⋀i :: ind. $Y i ⊑ $Y (‹Syntax.suc› i))

scoped macro "cfunChainᵢ" "(" F:isaExpr ")" : isaExpr =>
  `(isaExpr| ⋀i :: ind x :: ‹Syntax.D, Syntax.wfD›.
    $F i · x ⊑ $F (‹Syntax.suc› i) · x)

scoped macro "cfunLubᵢ" "(" F:isaExpr ")" : isaExpr =>
  `(isaExpr| Λ x. ‹Syntax.lub› (λi :: ind. $F i · x))

/-- These sentences quantify over actual object functions, predicates and sequences. -/
def Law.quote (l : Law) :
    HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ => (read M).law l) :=
  match l with
  | .sucNeZero => isa%[signature | ⋀i :: ind. ‹suc› i ≡ ‹zero› ⟹ PROP ‹falseProp›]
  | .sucInj => isa%[signature | ⋀i j :: ind. ‹suc› i ≡ ‹suc› j ⟹ i ≡ j]
  | .natInd => isa%[signature | ⋀P :: ind ⇒ bool. P ‹zero› ⟹
      (⋀i :: ind. P i ⟹ P (‹suc› i)) ⟹ (⋀i :: ind. P i)]
  | .belowRefl => isa%[signature | ⋀x :: ‹D, wfD›. x ⊑ x]
  | .belowTrans => isa%[signature | ⋀x y z :: ‹D, wfD›. x ⊑ y ⟹ y ⊑ z ⟹ x ⊑ z]
  | .belowAntisym => isa%[signature | ⋀x y :: ‹D, wfD›. x ⊑ y ⟹ y ⊑ x ⟹ x ≡ y]
  | .minimal => isa%[signature | ⋀x :: ‹D, wfD›. ⊥ ⊑ x]
  | .cpo => isa%[signature | ⋀Y :: ‹seq, wfSeq›. chainᵢ(Y) ⟹ (⋀z :: ‹D, wfD›.
      (⋀i :: ind. Y i ⊑ z) ≡ Trueprop (‹lub› Y ⊑ z))]
  | .contDef => isa%[signature | ⋀f :: ‹endo, wfEndo›. Trueprop (‹cont› f) ≡
      (⋀Y :: ‹seq, wfSeq›. chainᵢ(Y) ⟹ (⋀z :: ‹D, wfD›.
        (⋀i :: ind. f (Y i) ⊑ z) ≡ Trueprop (f (‹lub› Y) ⊑ z)))]
  | .admDef => isa%[signature | ⋀P :: ‹pred, wfPred›. Trueprop (‹adm› P) ≡
      (⋀Y :: ‹seq, wfSeq›. chainᵢ(Y) ⟹ (⋀i :: ind. P (Y i)) ⟹ P (‹lub› Y))]
  | .repCont => isa%[signature | ⋀F :: ‹C, wfC›. ‹cont› (‹rep› F)]
  | .repAbs => isa%[signature | ⋀f :: ‹endo, wfEndo›. ‹cont› f ⟹ ‹rep› (‹Syntax.abs› f) ≡ f]
  | .absRep => isa%[signature | ⋀F :: ‹C, wfC›. ‹Syntax.abs› (‹rep› F) ≡ F]
  | .iterateZero => isa%[signature | ⋀F :: ‹C, wfC› x :: ‹D, wfD›. ‹iterate› F x ‹zero› ≡ x]
  | .iterateSuc => isa%[signature | ⋀F :: ‹C, wfC› x :: ‹D, wfD› i :: ind.
      ‹iterate› F x (‹suc› i) ≡ F · ‹iterate› F x i]
  | .fixDef => isa%[signature | ⋀F :: ‹C, wfC›. ‹fix› F ≡ ‹lub› (‹iterate› F ⊥)]

/-- The side conditions on abstraction, leastness and Scott induction are explicit. -/
def Rule.quote (r : Rule) :
    HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ => (read M).rule r) :=
  match r with
  | .beta => isa%[signature | ⋀f :: ‹endo, wfEndo› x :: ‹D, wfD›.
      ‹cont› f ⟹ ‹Syntax.abs› f · x ≡ f x]
  | .mono => isa%[signature | ⋀F :: ‹C, wfC› x y :: ‹D, wfD›.
      x ⊑ y ⟹ F · x ⊑ F · y]
  | .lubApp => isa%[signature | ⋀F :: ‹mapSeq, wfMaps› Y :: ‹seq, wfSeq›.
      cfunChainᵢ(F) ⟹ chainᵢ(Y) ⟹ ‹lub› (λi :: ind. F i · Y i) ≡
        cfunLubᵢ(F) · ‹lub› Y]
  | .fixCont => isa%[signature | ⋀F :: ‹mapSeq, wfMaps›. cfunChainᵢ(F) ⟹
      ‹fix› cfunLubᵢ(F) ≡ ‹lub› (λi :: ind. ‹fix› (F i))]
  | .fixEq => isa%[signature | ⋀F :: ‹C, wfC›. ‹fix› F ≡ F · ‹fix› F]
  | .fixLeastBelow => isa%[signature | ⋀F :: ‹C, wfC› x :: ‹D, wfD›.
      F · x ⊑ x ⟹ ‹fix› F ⊑ x]
  | .iterateBelowFix => isa%[signature | ⋀F :: ‹C, wfC› i :: ind.
      ‹iterate› F ⊥ i ⊑ ‹fix› F]
  | .fixInd => isa%[signature | ⋀F :: ‹C, wfC› P :: ‹pred, wfPred›.
      ‹adm› P ⟹ P ⊥ ⟹ (⋀x :: ‹D, wfD›. P x ⟹ P (F · x)) ⟹ P (‹fix› F)]

end Silmaril.Logic.Isabelle.Logics.HOLCF
