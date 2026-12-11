module

public import Silmaril.Logic.Lem.Classes.Resolution.Defs

/-! # A recursion bound for Lem instance search -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes
open Core

variable {F : Fragment} {N n : Nat}

/-- The per-class lists in Lem's instance environment use registration order. -/
def Search.candidates (rs : List (Entry F)) (c : Class) :=
  rs.filter fun r => decide (r.profile.cls = c)

/-- Count rigid constructors on the longest path, including nominal arguments. -/
def Search.height : Ty n → Nat
  | .param _ => 0
  | .bool | .nat => 1
  | .list a => 1 + height a
  | .prod a b | .arr a b => 1 + max (height a) (height b)
  | .named _ _ ts => 1 + (List.ofFn fun i => height (ts i)).foldr max 0

/-- Only default prerequisites must decrease in class rank. Ordinary entries
may ask for any class, including themselves, on their constituent types. -/
def RankedDefaults (rs : List (Entry F)) (rank : Class → Fin N) : Prop :=
  ∀ r ∈ rs, r.profile.isDefault = true →
    ∀ p ∈ r.profile.spec.needs, rank p.cls < rank r.profile.cls

instance (rs : List (Entry F)) (rank : Class → Fin N) : Decidable (RankedDefaults rs rank) := by
  unfold RankedDefaults; infer_instance

/-- A sufficient recursion depth. Matching and alternatives need no fuel. -/
def Search.bound (rank : Class → Fin N) (g : Goal n) : Nat :=
  if isParam g.arg then 0 else (height g.arg - 1) * N + (rank g.cls).val + 1

end Silmaril.Logic.Lem.Classes
