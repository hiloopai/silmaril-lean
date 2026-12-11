module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Join
public import Silmaril.Logic.Lem.Indreln.Compile.Defs

/-! # Interpreting predicate symbols by terminating ground search -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel} (M : Model F) (B : Block F σ)

/-- A client may give a value-dependent measure even in a cyclic block.
A plan for a Core model has to work at every type assignment. -/
structure GroundPlan where
  eqs : ∀ δ, EqualArgs T σ δ
  ranking : ∀ δ, Ranking (δ := δ) M B
  admits : ∀ δ i (xs : Args T σ δ i), (ranking δ).domain i (ground xs)

namespace GroundPlan

variable {M B} (p : GroundPlan M B) (δ : TyEnv n) (i : Fin m)

def accepts (xs : Args T σ δ i) : Bool :=
  let q := ground xs
  let fuel := (p.ranking δ).rank i q + 1
  (run M (p.eqs δ) B fuel i q).toOption.any (!·.isEmpty)

def model : Model (declarations σ)
  | _, .rel j, ν => Curried.curry ν (σ j).types .bool (p.accepts ν j)

end GroundPlan

/-- Ground coverage and a strict order on the member graph are
decidable independently of the earlier model. -/
def Ordered (level : Fin m → Nat) : Prop :=
  ∀ k : Slot B, let r := clause B k
    conjunctive r.premise = true ∧ Covers r (fun _ => true) ∧
      ∀ j : Child r, level (child r j).rel < level r.head.rel

instance (level : Fin m → Nat) : Decidable (Ordered B level) := by
  unfold Ordered Slot Child
  infer_instance

namespace Schedule

/-- The ground mode may itself need premise outputs to recover
existential intermediates absent from the rule head. -/
def Grounded (level : Fin m → Nat) : Prop :=
  ∀ i, bounded B (level i + 1) i (fun _ => true) = true

instance (level : Fin m → Nat) : Decidable (Grounded B level) := by
  unfold Grounded; infer_instance

def model (eqs : ∀ δ, EqualArgs T σ δ) (level : Fin m → Nat) (_h : Grounded B level) :
    Model (declarations σ)
  | _, .rel i, δ => Curried.curry δ (σ i).types .bool fun xs =>
      (run M (eqs δ) B (level i + 1) i (ground xs)).toOption.any (!·.isEmpty)

end Schedule

/-- Built-in first-order values admit executable equality in every model. -/
def valueEq : (a : Ty n) → Option ((T : TypeModel) → (δ : TyEnv n) → DecidableEq (@Val n T δ a))
  | .bool => some fun _ _ => inferInstanceAs (DecidableEq Bool)
  | .nat => some fun _ _ => inferInstanceAs (DecidableEq Nat)
  | .list a => do
    let eq ← valueEq a
    return fun T δ =>
      letI := eq T δ
      inferInstanceAs (DecidableEq (List (@Val n T δ a)))
  | .prod a b => do
    let ea ← valueEq a
    let eb ← valueEq b
    return fun T δ =>
      letI := ea T δ
      letI := eb T δ
      inferInstanceAs (DecidableEq (@Val n T δ a × @Val n T δ b))
  | _ => none

def argumentEq (σ : Signature n m) : Option (∀ T δ, EqualArgs T σ δ) :=
  if h : ∀ i j, (valueEq ((σ i).types j)).isSome then
    some fun T δ i x y =>
      letI (j : Fin (σ i).arity) := (valueEq ((σ i).types j)).get (h i j) T δ
      decidable_of_iff (∀ j, x j = y j) funext_iff.symm
  else none

end Silmaril.Logic.Lem.Indreln.Generation
