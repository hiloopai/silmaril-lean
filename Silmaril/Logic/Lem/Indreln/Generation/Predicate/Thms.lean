module

public import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Thms
public import Silmaril.Logic.Lem.Indreln.Compile.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Predicate

/-! # An executable implementation of the generated Core meanings -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation.GroundPlan

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  {M : Model F} {B : Block F σ} (p : GroundPlan M B)

theorem accepts_iff (δ : TyEnv n) (i : Fin m) (xs : Args T σ δ i) :
    p.accepts δ i xs = true ↔ xs ∈ B.denotes M δ i :=
  Proofs.accepts_iff p δ i xs

theorem model_eq : p.model = (Compile.definitions B).model (Compile.model M) :=
  Proofs.model_eq p

def ordered (eqs : ∀ δ, EqualArgs T σ δ)
    (level : Fin m → Nat) (h : Ordered B level) : GroundPlan M B where
  eqs := eqs
  ranking _ := orderedRanking M (fun _ _ => true) level
    (fun r hr => by
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
      exact ⟨(h k).1, (h k).2.1⟩)
    (fun r hr => by
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
      exact (h k).2.2)
  admits _ _ _ _ _ := rfl

/-- Construct an implementation for all models, checking coverage and
an order supplied by the caller. Source order is the default. -/
def ordered? (B : Block F σ) (level : Fin m → Nat := Fin.val) :
    Option ((T : TypeModel) → (M : @Model T F) → GroundPlan M B) := do
  let eqs ← argumentEq σ
  if h : Ordered B level then return fun T M => ordered (M := M) (eqs T) level h
  else none

end Silmaril.Logic.Lem.Indreln.Generation.GroundPlan

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule

open Core

theorem model_eq {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
    (M : Model F) (B : Block F σ) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (eqs : ∀ δ, EqualArgs T σ δ) (level : Fin m → Nat) (h : Grounded B level) :
    model M B eqs level h = (Compile.definitions B).model (Compile.model M) :=
  Proofs.model_eq M B hc eqs level h

end Silmaril.Logic.Lem.Indreln.Generation.Schedule
