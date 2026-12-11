module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Defs

/-! # Coordinates of the right-associated payload used by Lem patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Adapter

variable {D J : TypeModel} {m n : Nat}

def Types.payloadBack : {m : Nat} → (a : Fin m → Types D J) →
    Value J (Payload.type (fun i => (a i).dst)) ≃ Value D (Payload.type (fun i => (a i).src))
  | 0, _ => Equiv.refl Bool
  | 1, a => (a 0).back
  | _+2, a => (a 0).back.prodCongr (Types.payloadBack fun i => a i.succ)

def Types.payload (a : Fin m → Types D J) : Types D J := ⟨_, _, Types.payloadBack a⟩

def Shape.payload : {m : Nat} → (Fin m → Shape n) → Shape n
  | 0, _ => .bool
  | 1, a => a 0
  | _+2, a => .prod (a 0) (Shape.payload fun i => a i.succ)

theorem Shape.payload_types (X : Fin n → Types D J) : {m : Nat} → (a : Fin m → Shape n) →
    (payload a).types X = Types.payload (fun i => (a i).types X)
  | 0, _ => rfl
  | 1, _ => rfl
  | _+2, a => congrArg ((a 0).types X).prod (Shape.payload_types X fun i => a i.succ)

namespace Guard

variable {F : Fragment} {M : @Model D F} (b : Focus D 0) (f : Includes M b)

def tagRef : Ref F 0 := letI := D; ⟨_, f.hom _ (b.law.symbol b.index b.sizes b.tag .test), b.args⟩
def selectorRef : Ref F 0 := letI := D; ⟨_, f.hom _ (b.law.symbol b.index b.sizes b.tag .select), b.args⟩

theorem payload_subst (σ : Fin n → Ty 0) : {m : Nat} → (a : Fin m → Ty n) →
    (Payload.type a).subst σ = Payload.type (fun i => (a i).subst σ)
  | 0, _ => rfl
  | 1, _ => rfl
  | _+2, a => congrArg (Ty.prod ((a 0).subst σ)) (payload_subst σ fun i => a i.succ)

theorem selector_type : (selectorRef b f).type = .arr b.self (Payload.type b.arg) :=
  congrArg (Ty.arr b.self) (payload_subst b.args b.fields)

end Guard
end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
