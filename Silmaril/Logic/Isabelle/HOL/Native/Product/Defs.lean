module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms

@[expose] public section

/-! # The representing predicates of Isabelle/HOL's Product_Type

`Pair_Rep a b` is a curried singleton predicate. HOL's product typedef
restricts to the range of these predicates. Operations below use only
this range. No new type or constant is postulated. -/

namespace Silmaril.Logic.Isabelle.HOL.Native.Product

open HOLLight
open HOLLight.Shallow (Quote)
open HOLLight.Shallow.Quote (app bvar equal ex lam select)

universe u

def predTy (a b : Ty) : Ty := .arr a (.arr b .bool)

variable (A B : Carrier.{u})

abbrev space : Carrier.{u} := .arr A (.arr B .bool)

noncomputable def rep (a : A) (b : B) (x : A) (y : B) : Carrier.bool.{u} :=
  Carrier.conj (Carrier.eq A x a) (Carrier.eq B y b)

noncomputable def domain (p : space A B) : Carrier.bool.{u} :=
  Carrier.ex A fun a => Carrier.ex B fun b => Carrier.eq (space A B) p (rep A B a b)

/-- Choice recovers the coordinates on the representing subset. -/
noncomputable def fst (p : A → B → Carrier.bool.{u}) : A :=
  Carrier.choose A (fun x => Carrier.ex B (p x))

noncomputable def snd (p : A → B → Carrier.bool.{u}) : B :=
  Carrier.choose B (fun y => Carrier.ex A (fun x => p x y))

variable {sig : Signature} {Γ : List Ty} {a b : Ty}
  (ha : a.WellFormed sig.tyOps) (hb : b.WellFormed sig.tyOps)

noncomputable def pairQuote : Quote.{u} sig Γ (.arr a (.arr b (predTy a b)))
    (fun M ρ _ _ => rep (Value M ρ a) (Value M ρ b)) :=
  let x := bvar (Γ := b :: a :: b :: a :: Γ) 1 rfl ha
  let y := bvar (Γ := b :: a :: b :: a :: Γ) 0 rfl hb
  lam ha (lam hb (lam ha (lam hb (andQuote (equal x (bvar 3 rfl ha)) (equal y (bvar 2 rfl hb))))))

noncomputable def domainQuote : Quote.{u} sig Γ (.arr (predTy a b) .bool)
    (fun M ρ _ _ => domain (Value M ρ a) (Value M ρ b)) :=
  let wf : (predTy a b).WellFormed sig.tyOps := ⟨ha, hb, trivial⟩
  let p := bvar (Γ := b :: a :: predTy a b :: Γ) 2 rfl wf
  let xy := app (app (pairQuote ha hb) (bvar 1 rfl ha)) (bvar 0 rfl hb)
  lam wf (ex (lam ha (ex (lam hb (equal p xy)))))

noncomputable def fstQuote : Quote.{u} sig Γ (.arr (predTy a b) a)
    (fun M ρ _ _ => fst (Value M ρ a) (Value M ρ b)) :=
  let wf : (predTy a b).WellFormed sig.tyOps := ⟨ha, hb, trivial⟩
  let p := bvar (Γ := a :: predTy a b :: Γ) 1 rfl wf
  lam wf (select (lam ha (ex (app p (bvar 0 rfl ha)))))

noncomputable def sndQuote : Quote.{u} sig Γ (.arr (predTy a b) b)
    (fun M ρ _ _ => snd (Value M ρ a) (Value M ρ b)) :=
  let wf : (predTy a b).WellFormed sig.tyOps := ⟨ha, hb, trivial⟩
  let p := bvar (Γ := a :: b :: predTy a b :: Γ) 2 rfl wf
  let body := app (app p (bvar 0 rfl ha)) (bvar 1 rfl hb)
  lam wf (select (lam hb (ex (lam ha body))))

end Silmaril.Logic.Isabelle.HOL.Native.Product
