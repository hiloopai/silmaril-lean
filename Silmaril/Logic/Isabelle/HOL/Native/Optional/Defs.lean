module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms
import Mathlib.Tactic.DSimpPercent

@[expose] public section

/-! # Implementing the equations of Isabelle's option datatype

Represent None by the empty predicate and Some by a singleton. The HOL
type also admits larger predicates. Case and selector equations are
claimed only on the image. Isabelle itself declares a datatype. -/

namespace Silmaril.Logic.Isabelle.HOL.Native.Optional

open HOLLight
open HOLLight.Shallow (Quote)
open HOLLight.Shallow.Quote (all app bvar equal ex falsity imp lam select)

universe u

def predTy (a : Ty) : Ty := .arr a .bool

variable (A B : Carrier.{u})

noncomputable def rep : Option A.val → A → Carrier.bool.{u}
  | none => fun _ => Carrier.falsity
  | some x => fun y => Carrier.eq A y x

noncomputable def cases (d : B) (f : A → B) (p : A → Carrier.bool.{u}) : B :=
  if (Carrier.ex A p).down then f (Carrier.choose A p) else d

/-- A witness belongs to the result precisely if it is the only witness.
This constructs the optional description without evaluating The on failure. -/
noncomputable def unique (p : A → Carrier.bool.{u}) (x : A) : Carrier.bool.{u} :=
  Carrier.conj (p x) (Carrier.all A fun y => Carrier.imp (p y) (Carrier.eq A x y))

variable {sig : Signature} {Γ : List Ty} {a b : Ty}
  (ha : a.WellFormed sig.tyOps) (hb : b.WellFormed sig.tyOps)

def noneQuote : Quote.{u} sig Γ (predTy a)
    (fun M ρ _ _ => rep (Value M ρ a) none) := dsimp% only [lam]
  lam ha falsity

def justQuote : Quote.{u} sig Γ (.arr a (predTy a))
    (fun M ρ _ _ x => rep (Value M ρ a) (some x)) := dsimp% only [lam, equal]
  lam ha (lam ha (equal (bvar 0 rfl ha) (bvar 1 rfl ha)))

def caseQuote : Quote.{u} sig Γ (.arr b (.arr (.arr a b) (.arr (predTy a) b)))
    (fun M ρ _ _ => cases (Value M ρ a) (Value M ρ b)) :=
  dsimp% only [lam, ifQuote, ex, app, select]
    let hp : (predTy a).WellFormed sig.tyOps := ⟨ha, trivial⟩
    let hf : (Ty.arr a b).WellFormed sig.tyOps := ⟨ha, hb⟩
    let p := bvar (Γ := predTy a :: .arr a b :: b :: Γ) 0 rfl hp
    lam hb (lam hf (lam hp (ifQuote (ex p) (app (bvar 1 rfl hf) (select p)) (bvar 2 rfl hb))))

def uniqueQuote : Quote.{u} sig Γ (.arr (predTy a) (predTy a))
    (fun M ρ _ _ => unique (Value M ρ a)) := dsimp% only [lam, andQuote, all, imp, app, equal]
  let hp : (predTy a).WellFormed sig.tyOps := ⟨ha, trivial⟩
  let y := bvar (Γ := a :: a :: predTy a :: Γ) 0 rfl ha
  let only := all (lam ha (imp (app (bvar 2 rfl hp) y) (equal (bvar 1 rfl ha) y)))
  lam hp (lam ha (andQuote (app (bvar 1 rfl hp) (bvar 0 rfl ha)) only))

/-- Isabelle Map.map_add prefers the result of the second lookup. -/
noncomputable def mapAdd (m n : A → B → Carrier.bool.{u}) (k : A) : B → Carrier.bool.{u} :=
  cases B (.arr B .bool) (m k) (fun v => rep B (some v)) (n k)

def mapTy (a b : Ty) := Ty.arr a (predTy b)

def addQuote : Quote.{u} sig Γ (.arr (mapTy a b) (.arr (mapTy a b) (mapTy a b)))
    (fun M ρ _ _ => mapAdd (Value M ρ a) (Value M ρ b)) := dsimp% only [lam, app]
  let hp : (predTy b).WellFormed sig.tyOps := ⟨hb, trivial⟩
  let hm : (mapTy a b).WellFormed sig.tyOps := ⟨ha, hp⟩
  let k := bvar (Γ := a :: mapTy a b :: mapTy a b :: Γ) 0 rfl ha
  let left := app (bvar 2 rfl hm) k
  let right := app (bvar 1 rfl hm) k
  lam hm (lam hm (lam ha (app (app (app (caseQuote hb hp) left) (justQuote hb)) right)))

end Silmaril.Logic.Isabelle.HOL.Native.Optional
