module

public import Silmaril.SSA.IndexedKrishnaswami.Operations
public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Products
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Sums

/-!
# Indexed equations in Neel Krishnaswami's native theories

Strict data satisfy the projection and reconstruction rules for pure fields.
Additive products support both rules without that restriction. The strict
switch rule binds an arbitrary effectful payload exactly once.
-/

public section

namespace SSA.Indexed

open Silmaril.Proofs.SSA.IndexedKrishnaswami

variable {S : Sig} {n : Nat} {Γ : Ctx S} {L : S.LTy}

namespace Iter

theorem get_tuple (A : Fin n → S.Ty) (i : Fin n) (x : ∀ j, Tm S .pure Γ (A j)) :
    VEqv (get A i (tuple A x)) (x i) :=
  pureProducts.pick_pack A i x

theorem tuple_get (A : Fin n → S.Ty) (v : Tm S .pure Γ (product.fold A)) :
    VEqv (tuple A (fun i => get A i v)) v :=
  pureProducts.pack_pick A v

theorem tuple_congr (A : Fin n → S.Ty) (x y : ∀ j, Tm S .pure Γ (A j))
    (h : ∀ j, VEqv (x j) (y j)) : VEqv (tuple A x) (tuple A y) :=
  pureProducts.pack_congr A x y h

theorem get_congr (A : Fin n → S.Ty) (i : Fin n) {x y : Tm S .pure Γ (product.fold A)}
    (h : VEqv x y) : VEqv (get A i x) (get A i y) :=
  pureProducts.pick_congr A i h

theorem cases_inj {C : S.Ty} (A : Fin n → S.Ty) (i : Fin n) (v : Tm S .imp Γ (A i))
    (k : ∀ j, Tm S .imp (A j :: Γ) C) : Eqv (cases A (inj A i v) k) (.let_ v (k i)) :=
  strictSwitch.switch_tag A k i v

theorem cases_inj_pure {C : S.Ty} (A : Fin n → S.Ty) (i : Fin n) (v : Tm S .pure Γ (A i))
    (k : ∀ j, Tm S .pure (A j :: Γ) C) : VEqv (cases A (inj A i v) k) ((k i).subst₁ v) :=
  pureSwitch.switch_tag A k i v

end Iter

namespace Lab

theorem get_tuple (A : Fin n → S.LTy) (i : Fin n) (x : ∀ j, Lbl S Γ L (A j)) :
    LEqv (get A i (tuple A x)) (x i) :=
  labProducts.pick_pack A i x

theorem tuple_get (A : Fin n → S.LTy) (v : Lbl S Γ L (labels.fold A)) :
    LEqv (tuple A (fun i => get A i v)) v :=
  labProducts.pack_pick A v

theorem tuple_congr (A : Fin n → S.LTy) (x y : ∀ j, Lbl S Γ L (A j))
    (h : ∀ j, LEqv (x j) (y j)) : LEqv (tuple A x) (tuple A y) :=
  labProducts.pack_congr A x y h

theorem get_congr (A : Fin n → S.LTy) (i : Fin n) {x y : Lbl S Γ L (labels.fold A)}
    (h : LEqv x y) : LEqv (get A i x) (get A i y) :=
  labProducts.pick_congr A i h

theorem cases_inj (A : Fin n → S.Ty) (i : Fin n) (v : Tm S .pure Γ (A i))
    (k : ∀ j, Reg S (A j :: Γ) L) : LEqv (cases A (Iter.inj A i v) k) ((k i).subst₁ v) :=
  labSwitch.switch_tag A k i v

end Lab

namespace EEC

open SSA.EEC (VTy Val Cmp VEq CEq)
variable {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} (U : SSA.EEC.Side S)

theorem get_tuple (A : Fin n → VTy S.Base) (i : Fin n) (x : ∀ j, Val S Ξ (A j)) :
    VEq U (get A i (tuple A x)) (x i) :=
  (valProducts U).pick_pack A i x

theorem tuple_get (A : Fin n → VTy S.Base) (v : Val S Ξ (product.fold A)) :
    VEq U (tuple A (fun i => get A i v)) v :=
  (valProducts U).pack_pick A v

theorem tuple_congr (A : Fin n → VTy S.Base) (x y : ∀ j, Val S Ξ (A j))
    (h : ∀ j, VEq U (x j) (y j)) : VEq U (tuple A x) (tuple A y) :=
  (valProducts U).pack_congr A x y h

theorem get_congr (A : Fin n → VTy S.Base) (i : Fin n) {x y : Val S Ξ (product.fold A)}
    (h : VEq U x y) : VEq U (get A i x) (get A i y) :=
  (valProducts U).pick_congr A i h

theorem proj_record (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n) (x : ∀ j, Cmp S Ξ Δ (A j)) :
    CEq U (proj A i (record A x)) (x i) :=
  (compProducts U).pick_pack A i x

theorem record_proj (A : Fin n → SSA.EEC.CTy S.Base) (v : Cmp S Ξ Δ (withs.fold A)) :
    CEq U (record A (fun i => proj A i v)) v :=
  (compProducts U).pack_pick A v

theorem record_congr (A : Fin n → SSA.EEC.CTy S.Base) (x y : ∀ j, Cmp S Ξ Δ (A j))
    (h : ∀ j, CEq U (x j) (y j)) : CEq U (record A x) (record A y) :=
  (compProducts U).pack_congr A x y h

theorem proj_congr (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n) {x y : Cmp S Ξ Δ (withs.fold A)}
    (h : CEq U x y) : CEq U (proj A i x) (proj A i y) :=
  (compProducts U).pick_congr A i h

theorem vcases_inj {C : VTy S.Base} (A : Fin n → VTy S.Base) (i : Fin n)
    (v : Val S Ξ (A i)) (k : ∀ j, Val S (A j :: Ξ) C) :
    VEq U (vcases A (inj A i v) k) ((k i).subst₁ v) :=
  (valSwitch U).switch_tag A k i v

theorem ccases_inj {C : SSA.EEC.CTy S.Base} (A : Fin n → VTy S.Base) (i : Fin n)
    (v : Val S Ξ (A i)) (k : ∀ j, Cmp S (A j :: Ξ) Δ C) :
    CEq U (ccases A (inj A i v) k) ((k i).subst₁ v) :=
  (cmpSwitch U).switch_tag A k i v

theorem matchSum_inject {C : SSA.EEC.CTy S.Base} (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n)
    (v : Cmp S Ξ Δ (A i)) (k : ∀ j, Cmp S Ξ (some (A j)) C) :
    CEq U (matchSum A (inject A i v) k) ((k i).ssubst v) :=
  (compSwitch U).switch_tag A k i v

end EEC
end SSA.Indexed
