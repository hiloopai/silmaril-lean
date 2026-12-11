module

public import Silmaril.Logic.Isabelle.HOL.Quotation.Thms
import Silmaril.Logic.Isabelle.HOL.Native.Examples
import Silmaril.Logic.Isabelle.HOL.Shallow.Examples
meta import Lean.Util.CollectAxioms

/-! # Isabelle inner syntax and correspondence regressions -/

namespace Silmaril.Logic.Isabelle.HOL.Quotation.Examples

open HOLLight
open Institution.Metatheory (HolSig)
open scoped HOL.Quotation

universe u

variable (S : HolSig)

/-! The native value is specified independently. The deep tree is executable. -/

def twice := isa_deep%[S | λf :: #0 ⇒ #0 x :: (#0). f (f x)]

noncomputable def twiceNative : HOLLight.Shallow.Term.{u} S.sig []
    (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) :=
  isa_shallow%[S | λf :: #0 ⇒ #0 x :: (#0). f (f x)]

theorem twice_agrees : (twice S).denote.{u} = twiceNative S :=
  denote_eq isa%[S | λf :: #0 ⇒ #0 x :: (#0). f (f x)]

example : twiceNative.{u} S = fun _ _ _ _ f x => f (f x) := rfl

/-! Quote the exact extensionality scheme of the native HOL theory. -/

def quotedExt {A B : Ty} (a : A.WellFormed S.sig.tyOps) (b : B.WellFormed S.sig.tyOps) :
    Pure.Sentence S :=
  isa_deep%[S | ⋀f g :: ‹A, a› ⇒ ‹B, b›.
    (⋀x :: ‹A, a›. f x = g x) ⟹ (λx :: ‹A, a›. f x) = (λx :: ‹A, a›. g x)]

example {A B : Ty} (a : A.WellFormed S.sig.tyOps) (b : B.WellFormed S.sig.tyOps) :
    (quotedExt S a b).val = HOL.Native.ext A B := rfl

example {A B : Ty} (a : A.WellFormed S.sig.tyOps) (b : B.WellFormed S.sig.tyOps) :
    Pure.Derives (HOL.Native.theory.obj S) [] [] (quotedExt S a b).val :=
  .extra (quotedExt S a b) (.inr (.ext A B))

/-! This judgment depends on both the free function and the proposition
parameter. Its right-hand side uses only Lean quantification and equality. -/

theorem fixes_iff (M : Model.{u} S.sig) (ρ : TypeValuation.{u})
    (ν : FreeEnv M ρ) (π : Nat → Prop) (n : Nat) :
    Pure.Holds (HOL.expand M) ρ ν π BoundEnv.empty
      (isa_deep%[S; f :: #0 ⇒ #0 := n | ⋀x :: (#0). PROP 2 ⟹ f x ≡ x]).val ↔
    ∀ x, π 2 → ν n (.arr (.var 0) (.var 0)) x = x :=
  holds_iff isa%[S; f :: #0 ⇒ #0 := n | ⋀x :: (#0). PROP 2 ⟹ f x ≡ x]
    (HOL.expand M) rfl ρ ν π BoundEnv.empty

/-! One outer Pure binder and two object binders sharing the argument p. -/

local macro "imageWitness" : isaExpr =>
  `(isaExpr| ⋀p :: bool. ∀f :: bool ⇒ bool. ∃x :: bool. x = f p)

def witness : Pure.Sentence S := isa_deep%[S | imageWitness]

theorem witness_agrees (M : Model.{u} S.sig) (ρ : TypeValuation.{u})
    (ν : FreeEnv M ρ) (π : Nat → Prop) :
    Pure.Holds (HOL.expand M) ρ ν π BoundEnv.empty (witness S).val ↔
      isa_shallow%[S | imageWitness] M ρ ν π BoundEnv.empty :=
  holds_iff isa%[S | imageWitness] (HOL.expand M) rfl ρ ν π BoundEnv.empty

theorem witness_valid (M : Model.{u} S.sig) : Pure.Valid (HOL.expand M) (witness S) :=
  fun ρ ν π => (witness_agrees S M ρ ν π).mpr fun p =>
    (Carrier.truth_all _ _).mpr fun f =>
      (Carrier.truth_ex _ _).mpr ⟨f p, (Carrier.truth_eq _ _).mpr rfl⟩

/-! Check parsing against exact trees, including judgments inferred in Pure positions. -/

example : (isa_deep%[S | ⋀x :: bool. x ⟹ x = True]).val =
    (HOL.Shallow.Examples.eqTrue.{0} S).formula := rfl

example : (isa_deep%[S | Trueprop (∀p :: bool. ∃q :: bool.
    q = (if p then False else True) ∧ q = (¬p))]).val =
    (HOL.Native.Examples.complement.{0} S).formula := rfl

example : (isa_deep%[S | ⟦PROP 0 ≡ PROP 2; Trueprop (True ⟶ False)⟧ ⟹ True ≡ False]).val =
    .imp (.propEq (.param 0) (.param 2))
      (.imp (.trueprop (.imp .truth .falsity)) (.eq .bool .truth .falsity)) := rfl

example : (isa_deep%[S | True = False = True]).term =
    .equal .bool (.equal .bool .truth .falsity) .truth := rfl

example : (isa_deep%[S | ¬True = False ∧ True ∨ False ⟶ True ⟷ False]).term =
    .imp (.disj (HOL.Native.andTerm (.neg (.equal .bool .truth .falsity)) .truth) .falsity)
      (.equal .bool .truth .falsity) := rfl

example : (isa_deep%[S | False ⟹ True ⟹ PROP 3]).val =
    .imp (.trueprop .falsity) (.imp (.trueprop .truth) (.param 3)) := rfl

example : (isa_deep%[S; F :: ind ⇒ bool ⇒ bool := 2, a :: ind := 6 | F a True]).term =
    .app (.app (.fvar 2 (.arr .ind (.arr .bool .bool))) (.fvar 6 .ind)) .truth := rfl

example (n : Nat) :
    isa_shallow%[S; f :: bool ⇒ bool := n | λx :: bool. f x] =
      (fun (M : Model.{u} S.sig) (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ)
        (_ : BoundEnv M ρ []) x => ν n (.arr .bool .bool) x) := rfl

/-! Name resolution, open splices and hygiene of extensions. -/

example : (isa_deep%[S; x :: ind := 7 | λx :: bool. (λx :: bool. x) x]).term =
    .lam .bool (.app (.lam .bool (.bvar 0)) (.bvar 0)) := rfl

private def ambient := HOLLight.Shallow.Quote.bvar.{u}
  (sig := S.sig) (Γ := [Ty.bool]) (A := .bool) 0 rfl trivial

example : (isa_deep%[S, [Ty.bool] | ⋀x :: bool. ∀y :: bool. ‹ambient S› ≠ x]).val =
    .all .bool (.trueprop (.all .bool (.lam .bool (.neg (.equal .bool (.bvar 2) (.bvar 1)))))) :=
  rfl

example : (isa_deep%[S, [Ty.bool] | ⋀x :: bool. PROP ‹HOL.Shallow.Quote.trueprop (ambient S)›]).val =
    .all .bool (.trueprop (.bvar 1)) := rfl

example (x : HOLLight.Shallow.Quote.{u} S.sig [Ty.bool] .bool (fun _ _ _ η => η 0 .bool rfl)) :
    isa_shallow%[S, [Ty.bool] | λx :: bool. ‹x›] = fun _ _ _ η _ => η 0 .bool rfl := rfl

local macro "ignoreBool" t:isaExpr:max : isaExpr => `(isaExpr| λx :: bool. $t)

example : (isa_deep%[S | λx :: bool. ignoreBool x]).term =
    .lam .bool (.lam .bool (.bvar 1)) := rfl

/-! Extend the type vocabulary locally. The resolver, binders, and the
remaining HOL operations are unchanged. -/

open Isabelle.Quotation (isaInput)

local elab "individuals%[" input:isaInput "]" : term =>
  elabDeep (fun s γ =>
    let b := backend .deep s γ
    { b with typeName := fun x =>
        if x.getId.eraseMacroScopes == `i then b.typeName (Lean.mkIdent `ind)
        else b.typeName x }) input

example : (individuals%[S | λx :: i. x]).term = .lam .ind (.bvar 0) := rfl

/-! Parse failures are distinct from name, layer, and HOL typing failures. -/

run_elab do
  for s in ["⋀f. f", "λx :: bool.", "(True", "PROP 0 ≡ PROP 1 ≡ PROP 2"] do
    if (Lean.Parser.runParserCategory (← Lean.getEnv) `isaExpr s).isOk then
      throwError "unexpectedly parsed {s}"

#check_failure isa%[S | λx :: bool. y]
#check_failure isa%[S; x :: bool := 0, x :: ind := 1 | x]
#check_failure isa_deep%[S; x :: bool := False | λx :: bool. x]
#check_failure isa_deep%[S; x :: ‹Ty.app 0 [], trivial› := 0 | True]
#check_failure isa%[S | λx :: unknownType. x]
#check_failure isa%[S | λx :: i. x]
#check_failure isa_deep%[S | if True then False else (λx :: bool. x)]
#check_failure isa%[S | (λx :: bool. x) = True]
#check_failure isa_deep%[S | True True]
#check_failure isa_shallow%[S | ∀x :: ind. x]
#check_failure isa_deep%[S | ⋀x :: ind. x ⟹ True]
#check_failure isa%[S | PROP 0 ≡ True]
#check_failure isa_shallow%[S | Trueprop (PROP 0)]
#check_failure isa_deep%[S | True ⟶ (True ⟹ True)]
#check_failure isa_deep%[S | λx :: bool. ‹ambient S›]

run_elab do
  for n in [``weakenTerm, ``weakenProp, ``denote_eq, ``holds_iff, ``twice_agrees, ``fixes_iff,
      ``witness_valid] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.HOL.Quotation.Examples
