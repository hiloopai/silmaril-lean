module

public import Silmaril.SSA.Krishnaswami.Cat.KForm.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Cat.KForm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/KForm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Model

variable {M : Model V} {A B C : V} {X Y Z : M.Obj}

/-- Two maps out of `I` with the same Kleisli form are equal. -/
theorem toK₀_injective (cY : Copow M M.I B Y) {Γ : V} {f f' : Γ ⟶ M.hom M.I Y}
    (h : toK₀ cY f = toK₀ cY f') : f = f' :=
  proof_toK₀_injective cY h

/-- 8.6(c): Kleisli forms commute with reindexing. -/
theorem toK₀_reidx (cY : Copow M M.I B Y) {Γ' Γ : V} (u : Γ' ⟶ Γ) (f : Γ ⟶ M.hom M.I Y) :
    toK₀ cY (u ≫ f) = M.Kd.reidx u (toK₀ cY f) := by
  show _ = u ≫ _
  rw [toK₀, toK₀, M.reidx_comp, cY.reidx_phi]

/-- 8.6(b), for a map out of `I` followed by a map between copowers: composition becomes
sequencing. -/
theorem toK₀_comp (cY : Copow M M.I B Y) (cZ : Copow M M.I C Z) {Γ : V} (f : Γ ⟶ M.hom M.I Y)
    (g : Γ ⟶ M.hom Y Z) : toK₀ cZ (M.comp f g) = M.Kd.bind (toK₀ cY f) (toK cY cZ g) := by
  show _ = M.comp (toK₀ cY f) (M.cocur (toK cY cZ g))
  rw [toK₀, toK₀, M.assoc, M.assoc, cY.phi_comp_cocur, cocur_toK]

/-- 8.6(f): on the copower `A · I` of the model the Kleisli form is the identity. -/
theorem toK₀_free {Γ : V} (f : Γ ⟶ M.hom M.I (M.cop A M.I)) :
    toK₀ (Copow.free M M.I A) f = f := by
  rw [toK₀, Copow.phi_free, M.comp_id]

/-- 8.6(f): `(v*in)° = ⌈v⌉`. -/
theorem toK₀_pure {Γ : V} (v : Γ ⟶ A) :
    toK₀ (Copow.free M M.I A) (v ≫ M.inn A M.I) = M.Kd.pure v :=
  toK₀_free _

/-- 8.6(e): `cocur(g)° = g°`. -/
theorem toK_cocur (cY : Copow M M.I B Y) {Γ : V} (g : Γ ⊗ A ⟶ M.hom M.I Y) :
    toK (Copow.free M M.I A) cY (M.cocur g) = toK₀ cY g := by
  have h : M.comp (snd Γ A ≫ (Copow.free M M.I A).inn) (fst Γ A ≫ M.cocur g) = g :=
    M.inn_cocur g
  rw [toK, toK₀, M.reidx_comp, ← M.assoc, h, cY.reidx_phi]

/-- 8.6(c) for case analysis on a value: `[g₁, g₂]₊° = [g₁°, g₂°]₊`. -/
theorem toK₀_case (cY : Copow M M.I C Y) {Γ : V} (g₁ : Γ ⊗ A ⟶ M.hom M.I Y)
    (g₂ : Γ ⊗ B ⟶ M.hom M.I Y) :
    toK₀ cY (Distributive.case g₁ g₂) = M.Kd.case (toK₀ cY g₁) (toK₀ cY g₂) := by
  show _ = Distributive.case (toK₀ cY g₁) (toK₀ cY g₂)
  rw [toK₀, toK₀, toK₀, ← cY.reidx_phi (fst Γ (A ⊕ₒ B)), ← M.case_comp, cY.reidx_phi,
    cY.reidx_phi]

/-- `(f ; cocur(g))° = f ▷ g°`, for `f` into the copower `A · I` of the model
(8.6(b), (e) and (f)). -/
theorem toK₀_comp_cocur (cZ : Copow M M.I C Z) {Γ : V} (f : Γ ⟶ M.hom M.I (M.cop A M.I))
    (g : Γ ⊗ A ⟶ M.hom M.I Z) :
    toK₀ cZ (M.comp f (M.cocur g)) = M.Kd.bind f (toK₀ cZ g) := by
  rw [toK₀_comp (Copow.free M M.I A) cZ, toK₀_free, toK_cocur]

/-- 8.6(c) for a case analysis on a value `v`. -/
theorem toK₀_lift_case (cY : Copow M M.I C Y) {Γ : V} (v : Γ ⟶ A ⊕ₒ B)
    (g₁ : Γ ⊗ A ⟶ M.hom M.I Y) (g₂ : Γ ⊗ B ⟶ M.hom M.I Y) :
    toK₀ cY (lift (𝟙 Γ) v ≫ Distributive.case g₁ g₂) =
      M.Kd.reidx (lift (𝟙 Γ) v) (M.Kd.case (toK₀ cY g₁) (toK₀ cY g₂)) := by
  rw [toK₀_reidx, toK₀_case]

/-- The Kleisli form of a map in a context with a variable of type `𝟘`. -/
theorem toK₀_abort (cY : Copow M M.I C Y) {Γ : V} (g : Γ ⊗ 𝟘_ V ⟶ M.hom M.I Y) :
    toK₀ cY g = M.Kd.abort :=
  Distributive.abort_ext _ _

/-- The Kleisli form of a map out of `∅`. -/
theorem toK_zero (cY : Copow M M.I C Y) {Γ : V} (g : Γ ⟶ M.hom M.empty Y) :
    toK (Copow.zero M M.I) cY g = M.Kd.abort :=
  Distributive.abort_ext _ _

/-- `(v*in ; t)° = ⟨id, v⟩*(t°)`.  In the dual model this is 8.6(f'),
`(t ; v*ev)° = ⟨id, v⟩*(t°)`. -/
theorem toK₀_inn_comp (cY : Copow M M.I C Y) {Γ : V} (v : Γ ⟶ A)
    (t : Γ ⟶ M.hom (M.cop A M.I) Y) :
    toK₀ cY (M.comp (v ≫ M.inn A M.I) t) =
      M.Kd.reidx (lift (𝟙 Γ) v) (toK (Copow.free M M.I A) cY t) := by
  rw [toK₀_comp (Copow.free M M.I A) cY, toK₀_pure, M.Kd.pure_bind]

/-- `(inl ; t)° = (id × inl)*(t°)`.  In the dual model this is the clause for `fst t` in
proofs.md §8.9(b). -/
theorem toK_inl_comp {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁)
    (c₂ : Copow M M.I A₂ X₂) (cY : Copow M M.I C Y) {Γ : V}
    (t : Γ ⟶ M.hom (M.coprod X₁ X₂) Y) :
    toK c₁ cY (M.comp (toUnit Γ ≫ M.cinl X₁ X₂) t) =
      M.Kd.reidx (Γ ◁ Distributive.inl A₁ A₂) (toK (c₁.sum c₂) cY t) := by
  rw [toK_comp c₁ (c₁.sum c₂) cY, toK_inl, M.Kd.pure_bind, M.Kd.reidx_reidx]
  refine M.Kd.reidx_congr ?_ _
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem toK_inr_comp {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁)
    (c₂ : Copow M M.I A₂ X₂) (cY : Copow M M.I C Y) {Γ : V}
    (t : Γ ⟶ M.hom (M.coprod X₁ X₂) Y) :
    toK c₂ cY (M.comp (toUnit Γ ≫ M.cinr X₁ X₂) t) =
      M.Kd.reidx (Γ ◁ Distributive.inr A₁ A₂) (toK (c₁.sum c₂) cY t) := by
  rw [toK_comp c₂ (c₁.sum c₂) cY, toK_inr, M.Kd.pure_bind, M.Kd.reidx_reidx]
  refine M.Kd.reidx_congr ?_ _
  apply CartesianMonoidalCategory.hom_ext <;> simp

section iteration

variable (IT : IterOn M.Kd)

/-- 8.6(g), empty stoup: `(s ; it(t))° = s° ▷ (t°)‡`. -/
theorem toK₀_comp_it (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (s : Γ ⟶ M.hom M.I X) (t : Γ ⟶ M.hom X (M.coprod Y X)) :
    toK₀ cY (M.comp s (it IT cX cY t)) =
      M.Kd.bind (toK₀ cX s) (IT.iter (toK cX (cY.sum cX) t)) := by
  rw [toK₀_comp cX cY, toK_it]

/-- 8.6(g), for a stoup of returner type: `(s ; it(t))° = s° ▷ (t°)‡`. -/
theorem toK_comp_it (cW : Copow M M.I C Z) (cX : Copow M M.I A X) (cY : Copow M M.I B Y)
    {Γ : V} (s : Γ ⟶ M.hom Z X) (t : Γ ⟶ M.hom X (M.coprod Y X)) :
    toK cW cY (M.comp s (it IT cX cY t)) =
      M.Kd.bind (toK cW cX s) (M.Kd.reidx (fst Γ C ▷ A) (IT.iter (toK cX (cY.sum cX) t))) := by
  rw [toK_comp cW cX cY, toK_it]

/-- `(it(t) ; g)° = (t°)‡ ▷ g°`.  In the dual model this is 8.6(g'),
`(s ; fx(t))° = (t°)‡ ▷ s°`. -/
theorem toK_it_comp (cX : Copow M M.I A X) (cY : Copow M M.I B Y) (cZ : Copow M M.I C Z)
    {Γ : V} (t : Γ ⟶ M.hom X (M.coprod Y X)) (g : Γ ⟶ M.hom Y Z) :
    toK cX cZ (M.comp (it IT cX cY t) g) =
      M.Kd.bind (IT.iter (toK cX (cY.sum cX) t)) (M.Kd.reidx (fst Γ A ▷ B) (toK cY cZ g)) := by
  rw [toK_comp cX cY cZ, toK_it]

end iteration

end Model

end SSA
