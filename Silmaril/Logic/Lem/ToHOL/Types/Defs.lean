module

public import Silmaril.Logic.Lem.Core.Defs
public import Silmaril.Logic.Institution.Metatheory.HOL

/-! # Ground types for a finite HOL sequent signature

Keep Boolean, individual and full function types structural. Assign each
remaining monotype a nullary operator by syntax, including the entire
instantiated type of a list, product or nominal family. -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {n : Nat}

/-- Types that require an entry in the operator table. -/
def atoms : Ty n → List (Ty n)
  | .bool | .nat => []
  | .arr a b => atoms a ++ atoms b
  | a => [a]

def Covers (xs : List (Ty n)) (a : Ty n) : Prop := atoms a ⊆ xs

theorem covers_arr {xs : List (Ty n)} {a b : Ty n} :
    Covers xs (.arr a b) ↔ Covers xs a ∧ Covers xs b :=
  List.append_subset

def ops (xs : List (Ty n)) : List Nat := xs.map fun _ => 0

def ty (xs : List (Ty n)) : Ty n → HOLLight.Ty
  | .bool => .bool
  | .nat => .ind
  | .arr a b => .arr (ty xs a) (ty xs b)
  | a => .app (xs.idxOf a) []

def scheme (xs : List (Ty n)) (a : Ty n) : HOLLight.Scheme := ⟨0, ty xs a⟩

def typeModel (tm : TypeModel) (xs : List (Ty n)) (δ : TyEnv n) : HOLLight.TypeModel.{0} where
  typeOp k _ := match xs[k]? with
    | some a => ⟨Val δ a, ⟨(a.denote δ).point⟩⟩
    | none => HOLLight.Carrier.unit

/-- Carrier before transport to a particular HOL type valuation. -/
def Rep (tm : TypeModel) (δ : TyEnv n) : Ty n → Type
  | .bool => ULift Bool
  | .nat => ULift Nat
  | .arr a b => Rep tm δ a → Rep tm δ b
  | a => Val δ a

/-- Function inputs travel backwards across the domain equivalence. -/
def repr (tm : TypeModel) (δ : TyEnv n) : (a : Ty n) → Val δ a ≃ Rep tm δ a
  | .bool => Equiv.ulift.symm
  | .nat => Equiv.ulift.symm
  | .arr a b => (repr tm δ a).arrowCongr (repr tm δ b)
  | .named _ _ _ => Equiv.refl _
  | .param _ => Equiv.refl _
  | .list _ => Equiv.refl _
  | .prod _ _ => Equiv.refl _

end Silmaril.Logic.Lem.ToHOL
