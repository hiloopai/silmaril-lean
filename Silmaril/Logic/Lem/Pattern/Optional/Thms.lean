module

public import Silmaril.Logic.Lem.Pattern.Optional.Defs
public import Silmaril.Logic.Lem.Pattern.Resolver.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Optional

/-! # Certified optional-value tests built from the generated Core eliminator -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Optional

open Core

variable (o : Optional) {I : TypeModel} (h : o.decl.Realizes I)
  {n d : Nat} {Γ : Ctx n d} (δ : TyEnv n) (a b : Ty n)

theorem cases_empty (ρ : Env δ Γ) (v : Val δ b) (f : Val δ a → Val δ b) :
    (o.casesOp a b).eval h.model δ ρ v f (o.emptyValue h δ a) = v :=
  Proofs.cases_empty o h δ a b ρ v f

theorem cases_wrap (ρ : Env δ Γ) (v : Val δ b) (f : Val δ a → Val δ b) (y : Val δ a) :
    (o.casesOp a b).eval h.model δ ρ v f (o.wrap h δ a y) = f y :=
  Proofs.cases_wrap o h δ a b ρ v f y

theorem cases (x : Val δ (o.ty a)) : x = o.emptyValue h δ a ∨ ∃ y, x = o.wrap h δ a y :=
  Proofs.cases o h δ a x

theorem tracks (base : @Observations I) : o.Tracks h (obs := o.observations h base) :=
  dite_eq_left rfl

variable {F : Fragment} {M : @Model I F} (A : Includes M h.model)
  {obs : @Observations I} (ok : o.Tracks h (obs := obs))

theorem empty_law (ρ : Env δ Γ) (u : Term F Γ (o.ty a)) :
    (o.test h a A false u).eval M δ ρ = true ↔
      u.eval M δ ρ = ((o.absent a).map A.hom).value M δ :=
  Proofs.empty_law o h δ a A ρ u

theorem present_law (ρ : Env δ Γ) (u : Term F Γ (o.ty a)) (otherwise : Default F a) (y : Val δ a) :
    (Shape.ctor ((o.present a).map A.hom)).rel M δ (u.eval M δ ρ) y ↔
      (o.test h a A true u).eval M δ ρ = true ∧ (o.select h a A otherwise u).eval M δ ρ = y :=
  Proofs.present_law o h δ a A ρ u otherwise y

include ok in
theorem empty_route (x : Val δ (o.ty a)) (hx : observe δ (o.ty a) x [] = false) :
    x = ((o.absent a).map A.hom).value M δ :=
  Proofs.empty_route o h δ a A ok x hx

include ok in
theorem present_route (x : Val δ (o.ty a)) (hx : observe δ (o.ty a) x [] = true) :
    ∃ y, x = ((o.present a).map A.hom).value M δ y ∧
      ∀ p, observe δ a y p = observe δ (o.ty a) x (false :: p) :=
  Proofs.present_route o h δ a A ok x hx

def empty : Constant M (o.ty a) where
  value := (o.absent a).map A.hom
  test := o.test h a A false
  law δ ρ u := empty_law o h δ a A ρ u
  route? := some ⟨[([], false)], [], fun δ x hx =>
    ⟨x, ⟨empty_route o h δ a A ok x (hx _ (.head _)), rfl⟩, fun _ => rfl⟩⟩

def view (otherwise : Default F a) : View M (.ctor ((o.present a).map A.hom)) where
  test := o.test h a A true
  select := o.select h a A otherwise
  law δ ρ u y := present_law o h δ a A ρ u otherwise y
  route? := some ⟨[([], true)], [false], fun δ x hx =>
    present_route o h δ a A ok x (hx _ (.head _))⟩

/-- A polymorphic default using the existing total selector on an empty list.
It needs no new constant or equation at the payload type. -/
def defaultTerm (D : Includes M Data.model) (L : Includes M Lists.model)
    (P : Includes M Primitives.model) (t : Ty n) : Default F t :=
  .app ((Data.fst t (.list t)).map D.hom)
    (.app ((Primitives.uncons t).map P.hom) ((Lists.nil t).map L.hom))

/-- Specialize either profile after canonical name resolution. -/
def head (isSome : Bool) (otherwise : (t : Ty n) → Option (Default F t)) : Head M n where
  arity := if isSome then 1 else 0
  instantiate t := do
    let .named c _ args := t | none
    if hc : c = o.decl.head then
      let a := args (hc.symm ▸ (0 : Fin 1))
      if e : o.ty a = t then
        if isSome then
          let v ← otherwise a
          return e ▸ .applied 0 a _ (o.view h a A ok v)
        return e ▸ .constant (o.empty h a A ok)
    none

end Silmaril.Logic.Lem.Pattern.Optional
