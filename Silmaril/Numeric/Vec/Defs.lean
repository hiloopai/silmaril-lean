module

public import Init.Data.Fin.Fold

/-! # Pure operations on finite tuples -/

@[expose] public section

universe u v w t

namespace Silmaril.Numeric

/-- A value for each lane, including the empty tuple when `n = 0`. -/
abbrev Vec (α : Type u) (n : Nat) := Fin n → α

namespace Vec

abbrev Mask (n : Nat) := Vec Bool n

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type t} {m n k : Nat}

/-- A lane specification may depend on the index as well as the value. -/
def All (P : Fin n → α → Prop) (x : Vec α n) : Prop := ∀ i, P i (x i)

def broadcast (a : α) : Vec α n := fun _ => a

def map (f : α → β) (x : Vec α n) : Vec β n := fun i => f (x i)

def mapIdx (f : Fin n → α → β) (x : Vec α n) : Vec β n := fun i => f i (x i)

def zipWith (f : α → β → γ) (x : Vec α n) (y : Vec β n) : Vec γ n :=
  fun i => f (x i) (y i)

def zipWith3 (f : α → β → γ → δ) (x : Vec α n) (y : Vec β n) (z : Vec γ n) : Vec δ n :=
  fun i => f (x i) (y i) (z i)

def select (mask : Mask n) (active inactive : Vec α n) : Vec α n :=
  fun i => if mask i then active i else inactive i

/-- Output-to-input indexing. Lanes may be omitted, repeated, or permuted. -/
def gather (indices : Fin m → Fin n) (x : Vec α n) : Vec α m := fun i => x (indices i)

/-- Each output chooses a bounded index in either source. -/
def shuffle (indices : Fin k → Sum (Fin m) (Fin n)) (x : Vec α m) (y : Vec α n) : Vec α k :=
  fun i => (indices i).elim x y

/-- Left fold from lane zero upwards. The seed is the result on an empty tuple. -/
def reduce (step : β → α → β) (seed : β) (x : Vec α n) : β :=
  Fin.foldl n (fun acc i => step acc (x i)) seed

end Vec
end Silmaril.Numeric
