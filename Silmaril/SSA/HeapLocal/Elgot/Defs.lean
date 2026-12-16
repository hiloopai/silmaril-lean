module

public import Silmaril.SSA.HeapLocal.Iteration.Thms

/-! # Carrying a separate footprint through iteration -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA HeapSlice
variable {A : Type} [DecidableEq A] {X Y Z : Obj A}

/-- Distribution of the separating tensor over a disjoint sum. -/
def dist (D X Y : Obj A) : Hom (tensor D (plus X Y)) (plus (tensor D X) (tensor D Y)) where
  toFun
    | ⟨d, .inl x, w, h⟩ => .inl ⟨d, x, w, h⟩
    | ⟨d, .inr y, w, h⟩ => .inr ⟨d, y, w, h⟩
  map_smul _ p := by rcases p with ⟨_, _ | _, _, _⟩ <;> rfl
  map_fp p := by rcases p with ⟨_, _ | _, _, _⟩ <;> rfl

def distribute (D X Y : Obj A) : CategoryTheory.Iso (tensor D (plus X Y)) (plus (tensor D X) (tensor D Y)) where
  hom := dist D X Y
  inv := copair (tensorMap (Hom.id D) (injL X Y)) (tensorMap (Hom.id D) (injR X Y))
  hom_inv_id := Hom.ext fun p => by rcases p with ⟨_, _ | _, _, _⟩ <;> rfl
  inv_hom_id := Hom.ext fun p => by cases p <;> rfl

variable [Infinite A] {b : Bool} (D : Obj A)

noncomputable def ctx (f : Arr b X Y) : Arr b (tensor D X) (tensor D Y) :=
  (tensorMap (Hom.id D) f).comp (strength b D Y)

theorem ctx_kc (f : Arr b X Y) (g : Arr b Y Z) :
    ctx D (kc f g) = kc (ctx D f) (ctx D g) :=
  congrArg (tensorMap (Hom.id D) f).comp (strength_extend b D g)

theorem ctx_unit (X : Obj A) : ctx D (HeapLocal.unit b X) = HeapLocal.unit b (tensor D X) :=
  strength_unit b D X

theorem ctx_copair (f : Arr b X Z) (g : Arr b Y Z) :
    ctx D (copair f g) = (dist D X Y).comp (copair (ctx D f) (ctx D g)) :=
  Hom.ext fun p => by rcases p with ⟨_, _ | _, _, _⟩ <;> rfl

theorem ctx_zero (X Y : Obj A) : ctx D (zero X Y) = zero (tensor D X) (tensor D Y) :=
  Hom.ext fun _ => Local.ext rfl rfl

noncomputable def loopCtx (f : K X (plus Y X)) : K (tensor D X) (plus (tensor D Y) (tensor D X)) :=
  kc (ctx D f) (ret true (dist D Y X))

end Silmaril.SSA.HeapLocal
