module

public import Silmaril.Logic.Lem.Directives.Family.Terms

/-! # Interpreting one specialization of a declared Lem constructor family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core
open Reconstruction.Expression (Lookup)

variable {n k : Nat} {D : TypeModel}

namespace Layout
variable (l : Layout n k) (δ : TyEnv n) {r : Ty n}

abbrev Payload := Σ i, Curried.Args δ (l.fields i)
abbrev Branches (r : Ty n) := Curried.Args δ (l.branch r)

def applyBranch (bs : l.Branches (D := D) δ r) (p : l.Payload (D := D) δ) : Val δ r :=
  Curried.uncurry δ (l.fields p.1) r (bs p.1) p.2

def finishValue : (ex : Bool) → Val δ (finish ex r) → Default ex (Val δ r) → Val δ r
  | true, v, _ => v
  | false, f, alt => f (alt rfl)

def run (f : Val δ (l.caseType r)) (x : Val δ l.carrier) (bs : l.Branches (D := D) δ r)
    (alt : Default l.exhaustive (Val δ r)) : Val δ r :=
  finishValue δ l.exhaustive (Curried.uncurry δ (l.branch r) _ (f x) bs) alt

variable (make : l.Payload (D := D) δ → Val δ l.carrier)

/-- Constructor injectivity, disjoint images and any promised coverage.
Nonexhaustive declarations may also happen to cover the carrier. -/
def Separates : Prop :=
  Function.Injective make ∧ (l.exhaustive = true → Function.Surjective make)

/-- Relational meaning of one family split, independent of a case function.
A nested pattern or later clause still has its own matching obligations. -/
def Result (x : Val δ l.carrier) (bs : l.Branches (D := D) δ r)
    (alt : Default l.exhaustive (Val δ r)) (y : Val δ r) : Prop :=
  (∃ p, make p = x ∧ y = l.applyBranch δ bs p) ∨
    (∃ h : l.exhaustive = false, x ∉ Set.range make ∧ y = alt h)

/-- Apply the callback to the original fields of each constructor. -/
def OnConstructors (f : Val δ (l.caseType r)) : Prop :=
  ∀ p bs alt, l.run δ f (make p) bs alt = l.applyBranch δ bs p

/-- The default matters only outside the union of the constructor images. -/
def OnMiss (f : Val δ (l.caseType r)) : Prop :=
  ∀ h : l.exhaustive = false, ∀ x ∉ Set.range make, ∀ bs alt, l.run δ f x bs alt = alt h

def Computes (f : Val δ (l.caseType r)) : Prop :=
  l.OnConstructors δ make f ∧ l.OnMiss δ make f

end Layout

namespace Checked
variable {F : Fragment} {get : Lookup F} {ns : Elaboration.Namespace} {src : Surface.DeclNode}
  {t : Surface.Target} (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (M : Model F) (δ : TyEnv n)

def make (p : (q.atTypes σ).Payload (D := D) δ) : Val δ (q.atTypes σ).carrier :=
  Curried.uncurry δ _ _ ((q.ctor σ p.1).value M δ) p.2

/-- Obligations at one permitted type assignment and result type.
A family without a case function still has separation and coverage obligations. -/
def Realizes (r : Ty n) : Prop :=
  (q.atTypes σ).Separates δ (q.make σ M δ) ∧
    ∀ p (has : q.casePath = some p), (q.atTypes σ).Computes δ (q.make σ M δ) ((q.elim σ has r).value M δ)

end Checked
end Silmaril.Logic.Lem.Directives.Family
