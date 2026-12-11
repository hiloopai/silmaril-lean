module

public import Silmaril.Numeric.Vec.Defs
public import Silmaril.Numeric.Vec.Simp

/-! # Projection, fusion and index transport -/

public section

universe u v w t

namespace Silmaril.Numeric.Vec

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type t} {m n k : Nat}

theorem ext {x y : Vec α n} (h : ∀ i, x i = y i) : x = y := funext h

@[devectorize] theorem all_iff (P : Fin n → α → Prop) (x : Vec α n) :
    All P x ↔ ∀ i, P i (x i) := Iff.rfl

@[devectorize] theorem broadcast_apply (a : α) (i : Fin n) : broadcast a i = a := rfl

@[devectorize] theorem map_apply (f : α → β) (x : Vec α n) (i : Fin n) :
    map f x i = f (x i) := rfl

@[devectorize] theorem mapIdx_apply (f : Fin n → α → β) (x : Vec α n) (i : Fin n) :
    mapIdx f x i = f i (x i) := rfl

@[devectorize] theorem zipWith_apply (f : α → β → γ) (x : Vec α n) (y : Vec β n) (i : Fin n) :
    zipWith f x y i = f (x i) (y i) := rfl

@[devectorize] theorem zipWith3_apply (f : α → β → γ → δ)
    (x : Vec α n) (y : Vec β n) (z : Vec γ n) (i : Fin n) :
    zipWith3 f x y z i = f (x i) (y i) (z i) := rfl

@[devectorize] theorem select_apply (mask : Mask n) (x y : Vec α n) (i : Fin n) :
    select mask x y i = if mask i then x i else y i := rfl

@[devectorize] theorem gather_apply (p : Fin m → Fin n) (x : Vec α n) (i : Fin m) :
    gather p x i = x (p i) := rfl

@[devectorize] theorem shuffle_apply (p : Fin k → Sum (Fin m) (Fin n))
    (x : Vec α m) (y : Vec α n) (i : Fin k) :
    shuffle p x y i = (p i).elim x y := rfl

@[devectorize] theorem reduce_eq_foldl (f : β → α → β) (b : β) (x : Vec α n) :
    reduce f b x = Fin.foldl n (fun acc i => f acc (x i)) b := rfl

theorem map_map (f : β → γ) (g : α → β) (x : Vec α n) :
    map f (map g x) = map (fun a => f (g a)) x := rfl

theorem map_zipWith (f : γ → δ) (g : α → β → γ) (x : Vec α n) (y : Vec β n) :
    map f (zipWith g x y) = zipWith (fun a b => f (g a b)) x y := rfl

theorem gather_gather (p : Fin k → Fin m) (q : Fin m → Fin n) (x : Vec α n) :
    gather p (gather q x) = gather (q ∘ p) x := rfl

theorem gather_mapIdx (p : Fin m → Fin n) (f : Fin n → α → β) (x : Vec α n) :
    gather p (mapIdx f x) = mapIdx (fun i => f (p i)) (gather p x) := rfl

theorem gather_select (p : Fin m → Fin n) (mask : Mask n) (x y : Vec α n) :
    gather p (select mask x y) = select (gather p mask) (gather p x) (gather p y) := rfl

theorem all_select {P : Fin n → α → Prop} {mask : Mask n} {x y : Vec α n}
    (hx : ∀ i, mask i = true → P i (x i)) (hy : ∀ i, mask i = false → P i (y i)) :
    All P (select mask x y) := by
  intro i
  cases h : mask i <;> simp [select, h, hx, hy]

/-- Split a reduction at any lane, carrying the accumulator into the suffix. -/
theorem reduce_split (f : β → α → β) (b : β) (x : Vec α (m + n)) :
    reduce f b x =
      reduce f (reduce f b (gather (Fin.castAdd n) x)) (gather (Fin.natAdd m) x) :=
  Fin.foldl_add _ _

end Silmaril.Numeric.Vec
