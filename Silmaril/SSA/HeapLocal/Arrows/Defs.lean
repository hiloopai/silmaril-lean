module

public import Silmaril.SSA.HeapLocal.Comm.Thms

/-! # Kleisli arrows and binary coproducts in the heap slice -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] {X Y Z W : Obj A}

/-- A disjoint sum retains the footprint of the selected branch. -/
@[implicit_reducible] def plus (X Y : Obj A) : Obj A where
  carrier := X ⊕ Y
  fp := Sum.elim X.fp Y.fp
  fp_smul π z := by cases z <;> simp

def injL (X Y : Obj A) : Hom X (plus X Y) := ⟨Sum.inl, fun _ _ => rfl, fun _ => rfl⟩

def injR (X Y : Obj A) : Hom Y (plus X Y) := ⟨Sum.inr, fun _ _ => rfl, fun _ => rfl⟩

def copair (f : Hom X Z) (g : Hom Y Z) : Hom (plus X Y) Z where
  toFun := Sum.elim f g
  map_smul π z := by cases z <;> first | exact f.map_smul π _ | exact g.map_smul π _
  map_fp z := by cases z <;> first | exact f.map_fp _ | exact g.map_fp _

@[simp] theorem injL_copair (f : Hom X Z) (g : Hom Y Z) : (injL X Y).comp (copair f g) = f := rfl
@[simp] theorem injR_copair (f : Hom X Z) (g : Hom Y Z) : (injR X Y).comp (copair f g) = g := rfl

theorem copair_unique (f : Hom (plus X Y) Z) :
    copair ((injL X Y).comp f) ((injR X Y).comp f) = f :=
  Hom.ext fun z => by cases z <;> rfl

theorem copair_comp (f : Hom X Z) (g : Hom Y Z) (k : Hom Z W) :
    (copair f g).comp k = copair (f.comp k) (g.comp k) :=
  Hom.ext fun z => by cases z <;> rfl

variable [Infinite A] {b : Bool}

abbrev Arr (b : Bool) (X Y : Obj A) := Hom X (T b Y)

noncomputable def kc (f : Arr b X Y) (g : Arr b Y Z) : Arr b X Z := f.comp (extend g)

def ret (b : Bool) (f : Hom X Y) : Arr b X Y := f.comp (HeapLocal.unit b Y)

theorem kc_assoc (f : Arr b X Y) (g : Arr b Y Z) (k : Arr b Z W) :
    kc (kc f g) k = kc f (kc g k) :=
  congrArg f.comp (extend_comp g k)

@[simp] theorem unit_kc (f : Arr b X Y) : kc (HeapLocal.unit b X) f = f := unit_extend f

@[simp] theorem kc_unit (f : Arr b X Y) : kc f (HeapLocal.unit b Y) = f := by
  rw [kc, extend_unit]; rfl

@[simp] theorem ret_kc (f : Hom X Y) (g : Arr b Y Z) : kc (ret b f) g = f.comp g :=
  congrArg f.comp (unit_extend g)

theorem pre_kc (f : Hom X Y) (g : Arr b Y Z) (k : Arr b Z W) :
    kc (f.comp g) k = f.comp (kc g k) := rfl

theorem copair_kc (f : Arr b X Z) (g : Arr b Y Z) (k : Arr b Z W) :
    kc (copair f g) k = copair (kc f k) (kc g k) :=
  copair_comp f g (extend k)

end Silmaril.SSA.HeapLocal
