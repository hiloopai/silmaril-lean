module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Layer

/-! # Exact maps of layers and their nested guards -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
open Core Datatype Datatype.Indexed

variable {D : TypeModel} {H : Header} {G : Group H}
  {h : Adapter.Interpretation G D} {i : H.Index} {q : Instance (h.head i)} {A B : Type}

/-- Recover the field on a guarded hit, independently of the value on a miss. -/
theorem Unary.match_iff (a : Unary h i q A) (x : Carrier D (h.head i) q) (v : A) :
    x = a.make v ↔ a.hit x = true ∧ a.get x = v :=
  Proofs.unary_match a x v

/-- The constructor partition and unary layouts suffice. No equations about clients are inputs. -/
noncomputable def layer (a : Unary h i q A) (b : Unary h i q B)
    (different : a.tag ≠ b.tag) (both : ∀ c, c = a.tag ∨ c = b.tag) :
    Layer (Carrier D (h.head i) q) A B :=
  ⟨Equiv.ofBijective (Sum.elim a.make b.make) (by exact Proofs.bijective a b different both),
    b.hit, b.get, b.match_iff⟩

namespace Layer
variable {X Y C E : Type} (l : Layer X A B) (r : Layer Y C E) (a : A ≃ C) (b : B ≃ E)

@[simp] theorem hit_right (v : B) : l.hit (l.pack (.inr v)) = true := ((l.match_iff _ v).mp rfl).1
@[simp] theorem get_right (v : B) : l.get (l.pack (.inr v)) = v := ((l.match_iff _ v).mp rfl).2
@[simp] theorem hit_left (u : A) : l.hit (l.pack (.inl u)) = false := by
  apply Bool.eq_false_iff.mpr; intro hit
  cases l.pack.injective ((l.match_iff _ _).mpr ⟨hit, rfl⟩)

@[simp] theorem map_left (u : A) : map l r a b (l.pack (.inl u)) = r.pack (.inl (a u)) := by
  simp [map]

@[simp] theorem map_right (v : B) : map l r a b (l.pack (.inr v)) = r.pack (.inr (b v)) := by
  simp [map]

theorem map_hit (x : X) : r.hit (map l r a b x) = l.hit x := by
  obtain ⟨u | v, rfl⟩ := l.pack.surjective x <;> simp

theorem map_get (x : X) (ok : l.hit x = true) : r.get (map l r a b x) = b (l.get x) := by
  conv_lhs => rw [(l.match_iff x _).mpr ⟨ok, rfl⟩, map_right, get_right]

/-- A guarded branch transports for any continuation, even when the two
selectors use unrelated points on a miss. -/
theorem guarded_map {Z : Type} (x : X) (yes : E → Z) (no : Z) :
    (if r.hit (l.map r a b x) then yes (r.get (l.map r a b x)) else no) =
      (if l.hit x then yes (b (l.get x)) else no) := by
  rw [map_hit]; split <;> rename_i ok
  · rw [map_get _ _ _ _ _ ok]
  · rfl

variable {V K R W J T : Type} (v : Layer V A (A × K)) (k : Layer K (List R) (Bool × A))
  (w : Layer W C (C × J)) (j : Layer J (List T) (Bool × C)) (e : R ≃ T) (p : A ≃ C)

def graft : V ≃ W :=
  v.map w p (p.prodCongr (k.map j e.listEquivOfEquiv ((Equiv.refl Bool).prodCongr p)))

@[simp] theorem fetch_load (d flag : A) (p : Bool × A) :
    fetch v k d (v.pack (.inr (flag, k.pack (.inr p)))) = p.2 := by simp [fetch, guard]

@[simp] theorem fetch_leaf (d x : A) : fetch v k d (v.pack (.inl x)) = d := by simp [fetch, guard]

@[simp] theorem fetch_back (d flag : A) (xs : List R) :
    fetch v k d (v.pack (.inr (flag, k.pack (.inl xs)))) = d := by simp [fetch, guard]

theorem graft_grow (f x : A) : graft v k w j e p (grow v k f x) = grow w j (p f) (p x) := by
  simp [graft, grow]

theorem graft_guard (t : V) : guard w j (graft v k w j e p t) = guard v k t := by
  obtain ⟨x | ⟨f, y⟩, rfl⟩ := v.pack.surjective t <;> simp [guard, graft, map_hit]

theorem graft_fetch (d : A) (t : V) : fetch w j (p d) (graft v k w j e p t) = p (fetch v k d t) := by
  obtain ⟨x | ⟨f, y⟩, rfl⟩ := v.pack.surjective t
  · simp [graft]
  · obtain ⟨xs | z, rfl⟩ := k.pack.surjective y <;> simp [graft]

end Layer
end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
