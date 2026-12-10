module

public import Silmaril.Logic.Isabelle.HOL.Native.Defs

@[expose] public section

/-! # Certified Pure quotations of the additional rule schemes -/

namespace Silmaril.Logic.Isabelle.HOL.Native

open HOLLight (Ty Value Carrier)
open Institution.Metatheory (HolSig)
open HOLLight.Shallow.Quote (bvar lam app equal disj select truth falsity)
open Shallow.Quote (all imp trueprop)

universe u

variable {S : HolSig} {A B : Ty}

noncomputable def extQuote (a : A.WellFormed S.sig.tyOps) (b : B.WellFormed S.sig.tyOps) :
    Shallow.Quote.{u} S [] (fun M ρ _ _ _ => ∀ f g : Value M ρ (.arr A B),
      (∀ x, Carrier.Truth (Carrier.eq (Value M ρ B) (f x) (g x))) →
        Carrier.Truth (Carrier.eq (Value M ρ (.arr A B)) (fun x => f x) (fun x => g x))) :=
  let wf : (Ty.arr A B).WellFormed S.sig.tyOps := ⟨a, b⟩
  let x := bvar (Γ := [A, .arr A B, .arr A B]) 0 rfl a
  let f := app (bvar 2 rfl wf) x
  let g := app (bvar 1 rfl wf) x
  all wf (all wf (imp (all a (trueprop (equal f g))) (trueprop (equal (lam a f) (lam a g)))))

noncomputable def theEqQuote (a : A.WellFormed S.sig.tyOps) :
    Shallow.Quote.{u} S [] (fun M ρ _ _ _ => ∀ x : Value M ρ A,
      Carrier.Truth (Carrier.eq (Value M ρ A)
        (Carrier.choose (Value M ρ A) (fun y => Carrier.eq (Value M ρ A) y x)) x)) :=
  let y := bvar (Γ := [A, A]) 0 rfl a
  let pred := lam a (equal y (bvar 1 rfl a))
  all a (trueprop (equal (select pred) (bvar 0 rfl a)))

noncomputable def casesQuote (S : HolSig) :
    Shallow.Quote.{u} S [] (fun _ _ _ _ _ => ∀ p : Carrier.bool.{u},
      Carrier.Truth (Carrier.disj (Carrier.eq Carrier.bool p Carrier.truth)
        (Carrier.eq Carrier.bool p Carrier.falsity))) :=
  let p := bvar (sig := S.sig) (Γ := [.bool]) (A := .bool) 0 rfl trivial
  all (A := .bool) trivial (trueprop (disj (equal p truth) (equal p falsity)))

noncomputable def someQuote (a : A.WellFormed S.sig.tyOps) :
    Shallow.Quote.{u} S [] (fun M ρ _ _ _ => ∀ (p : Value M ρ (.arr A .bool)) (x : Value M ρ A),
      Carrier.Truth (p x) → Carrier.Truth (p (Carrier.choose (Value M ρ A) p))) :=
  let wf : (Ty.arr A .bool).WellFormed S.sig.tyOps := ⟨a, trivial⟩
  let p := bvar (Γ := [A, .arr A .bool]) 1 rfl wf
  all wf (all a (imp (trueprop (app p (bvar 0 rfl a))) (trueprop (app p (select p)))))

end Silmaril.Logic.Isabelle.HOL.Native
