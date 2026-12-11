module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Defs

/-! # Coordinates of curried constructor references -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core

variable {D J : TypeModel} {m n : Nat}

def Types.arrowBack : {m : Nat} → (a : Fin m → Types D J) → (b : Types D J) →
    Value J (Ty.arrows (fun i => (a i).dst) b.dst) ≃ Value D (Ty.arrows (fun i => (a i).src) b.src)
  | 0, _, b => b.back
  | _ + 1, a, b => (a 0).back.arrowCongr (Types.arrowBack (fun i => a i.succ) b)

def Types.arrows (a : Fin m → Types D J) (b : Types D J) : Types D J :=
  ⟨_, _, Types.arrowBack a b⟩

def Shape.arrows : {m : Nat} → (Fin m → Shape n) → Shape n → Shape n
  | 0, _, b => b
  | _ + 1, a, b => .arr (a 0) (Shape.arrows (fun i => a i.succ) b)

theorem Shape.types_arrows (X : Fin n → Types D J) (a : Fin m → Shape n) (b : Shape n) :
    (arrows a b).types X = Types.arrows (fun i => (a i).types X) (b.types X) := by
  induction m with
  | zero => rfl
  | succ _ ih => exact congrArg ((a 0).types X).arr (ih fun i => a i.succ)

def Types.uncurry {D : TypeModel} {m : Nat} (x : Fin m → Ty 0) (y : Ty 0)
    (f : Value D (Ty.arrows x y)) (ys : ∀ i, Value D (x i)) : Value D y :=
  @Curried.uncurry _ D Fin.elim0 _ x y f ys

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
