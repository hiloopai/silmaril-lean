module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Quotation

@[expose] public section

/-! # Agreement with Isabelle notation and tests of the HOLCF rule premises -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Examples

open HOLLight Syntax OmegaCompletePartialOrder
open scoped Isabelle.HOL.Quotation

universe u

/-- These sentences quantify over actual object functions, predicates and sequences. -/
private def lawExpr (l : Law) :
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
private def ruleExpr (r : Rule) :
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

-- Check the entire certificate, including the literal Pure formula.
example (l : Law) : l.quote.{u} = lawExpr l := by cases l <;> rfl
example (r : Rule) : r.quote.{u} = ruleExpr r := by cases r <;> rfl

example : Derivation.fixBottom.{u} =
    isa%[signature | ⋀F :: ‹C, wfC›. (‹fix› F ≡ ⊥) ≡ (F · ⊥ ≡ ⊥)] := rfl

example : Derivation.contFixInd.{u} =
    isa%[signature | ⋀f :: ‹endo, wfEndo› P :: ‹pred, wfPred›. ‹cont› f ⟹ ‹adm› P ⟹
      P ⊥ ⟹ (⋀x :: ‹D, wfD›. P x ⟹ P (f x)) ⟹ P (‹fix› (‹Syntax.abs› f))] := rfl

/-- Fixrec.fix_id in the recursive binder notation. -/
def fixId : HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ =>
    (read M).fix ((read M).abs id) = (read M).bottom) :=
  isa%[signature | (μ x. x) ≡ ⊥]

/-- Drop only the admissibility hypothesis of fix_ind. -/
def unguardedInd : HOL.Shallow.Quote.{0} signature [] (fun M _ _ _ _ =>
    ∀ F (P : Model.domain M → Carrier.bool), Carrier.Truth (P (read M).bottom) →
      (∀ x, Carrier.Truth (P x) → Carrier.Truth (P ((read M).rep F x))) →
      Carrier.Truth (P ((read M).fix F))) :=
  isa%[signature | ⋀F :: ‹C, wfC› P :: ‹pred, wfPred›.
    P ⊥ ⟹ (⋀x :: ‹D, wfD›. P x ⟹ P (F · x)) ⟹ P (‹fix› F)]

/-- Try replacing the continuity hypothesis of beta_cfun by monotonicity. -/
def monotoneBeta : HOL.Shallow.Quote.{0} signature [] (fun M _ _ _ _ =>
    ∀ f, (∀ x y, (read M).le x y → (read M).le (f x) (f y)) →
      ∀ x, (read M).rep ((read M).abs f) x = f x) :=
  isa%[signature | ⋀f :: ‹endo, wfEndo›.
    (⋀x y :: ‹D, wfD›. x ⊑ y ⟹ f x ⊑ f y) ⟹ (⋀x :: ‹D, wfD›. ‹Syntax.abs› f · x ≡ f x)]

/-- The domain of vertical naturals, with successor extended by ∞ ↦ ∞. -/
noncomputable def successor : ℕ∞ →𝒄 ℕ∞ where
  toFun x := x + 1
  monotone' _ _ h := add_le_add_left h 1
  map_ωSup' c := ENat.iSup_add (fun i => c i)

noncomputable def omegaModel : NativeModel.{0} signature :=
  ⟨domainModel ℕ∞, domainModel_interprets ℕ∞⟩

/-- A HOL interpretation that assigns bottom to every fixed point. -/
noncomputable def badFix : HOLLight.Model.{0} signature.sig :=
  write ⟨ℕ∞, ⟨⊥⟩⟩ ⟨ℕ∞ →𝒄 ℕ∞, ⟨⊥⟩⟩ { standard ℕ∞ with fix := fun _ => ⊥ }

end Silmaril.Logic.Isabelle.Logics.HOLCF.Examples
