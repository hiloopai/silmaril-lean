module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Defs

/-! # Direct interpretation in the chosen datatype carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression
open Core Elaboration Adapter Reconstruction.Expression

variable {gs : List Adapter.Family} {D : TypeModel} {n : Nat} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {ns : Namespace}
  {fs : Fields} {qs : Fin n → Site ps}

abbrev Carriers (gs : List Adapter.Family) (D : TypeModel) :=
  ∀ g ∈ gs, g.schema.group.Realizes D

variable (L : Carriers gs D)

def Layout.branch (b : Layout gs n) : Branch D n :=
  ⟨_, _, L _ b.family.property, b.index, b.tag, anchor, b.args⟩

/-- Specialize the curried injection at the complete type substitution. -/
def Layout.constructor (b : Layout gs n) (δ : TyEnv n) : Val δ (b.sig.body.subst b.args) :=
  let θ := fun i => (b.args i).denote δ
  cast (congrArg HOL.Pointed.carrier (b.sig.body.denote_subst b.args δ).symm)
    (Curried.curry θ _ _ ((b.branch L).law.make anchor θ b.index b.tag))

def Operand.read {A : Site ps → Type} (x : Operand qs ls Γ a) (cs : ∀ i, A (qs i)) :
    A ⟨ls, Γ, x.source.val, a⟩ := x.site ▸ cs x.index

variable {r : Row gs ps.length} {base : Option (Operand qs ls Γ r.layout.self)} {j : r.layout.Slot}
    (δ : TyEnv ps.length) (cs : ∀ i, (qs i).Value δ) (ρ : Core.Env δ Γ)

def Slot.value : Slot r ns fs base j → Val δ (r.layout.arg j)
  | .write _ _ rhs .. => rhs.read (A := Site.Value δ) cs ρ
  | .keep old .. => (r.layout.branch L).project δ (old.read (A := Site.Value δ) cs ρ) j

def Assignments.value (xs : Assignments r ns fs base) : Val δ r.layout.self :=
  (r.layout.branch L).build δ fun j => (xs.slots j).value L δ cs ρ

def meaning : Handler (Form gs ns ps) (Site.Value δ)
  | _, _, _, .ctor b .., _, _ => b.constructor L δ
  | _, _, _, .split .., c, ρ => c 0 ρ
  | _, _, _, .get r j .., c, ρ => (r.layout.branch L).project δ (c 0 ρ) j
  | _, _, _, .record _ _ xs, c, ρ => xs.value L δ c ρ

end Silmaril.Logic.Lem.Datatype.Source.Expression
