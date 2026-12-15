module

public import Silmaril.SSA.Krishnaswami.Cat.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Elgot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Elgot models and Kleisli forms (proofs.md §8.3, §8.4(c), §8.6)

An Elgot model is a model with iteration operators on its two indexed Freyd categories `K_d` and
`K_l`.

A map between two copowers of `I` has a *Kleisli form*, an element of `K_d`.  The passage is a
bijection (`toK`, `ofK`), and it turns composition into sequencing.  Through it an iteration
operator on `K_d` gives an operator `it` on maps `X → Y ⊕ X` between copowers of `I`, and the
laws (E1)–(E4) become the four laws of `it` proved at the end.  The label side is the same
construction in the dual model.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- An Elgot model (proofs.md §8.3): a model with iteration on `K_d` and on `K_l`. -/
structure ElgotModel (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] extends Model V where
  /-- iteration for `K_d`; it interprets iter -/
  itD : IterOn toModel.Kd
  /-- iteration for `K_l`; it interprets fix -/
  itL : IterOn toModel.Kl

/-- The dual of an Elgot model: the dual model, with the two iteration operators exchanged. -/
def ElgotModel.dual (M : ElgotModel V) : ElgotModel V where
  toModel := M.toModel.dual
  itD := M.itL
  itL := M.itD

theorem ElgotModel.dual_dual (M : ElgotModel V) : M.dual.dual = M := rfl

/-- The indexed Elgot Freyd category that interprets the direct fragment. -/
def ElgotModel.KD (M : ElgotModel V) : IndexedElgotFreyd.{v} V := M.Kd.withIter M.itD

/-- The indexed Elgot Freyd category that interprets the label fragment. -/
def ElgotModel.KL (M : ElgotModel V) : IndexedElgotFreyd.{v} V := M.Kl.withIter M.itL

namespace Model

variable {M : Model V}

/-! ## Kleisli forms -/

section forms

variable {A B C : V} {X Y Z : M.Obj}

/-- The comparison map from a copower of `I` by `B` to the copower `B · I` of the model. -/
def Copow.phi (c : Copow M M.I B Y) (Γ : V) : Γ ⟶ M.hom Y (M.cop B M.I) :=
  c.cocur (snd Γ B ≫ M.inn B M.I)

/-- The inverse of `phi`. -/
def Copow.phiInv (c : Copow M M.I B Y) (Γ : V) : Γ ⟶ M.hom (M.cop B M.I) Y :=
  M.cocur (snd Γ B ≫ c.inn)

theorem Copow.reidx_phi (c : Copow M M.I B Y) {Γ' Γ : V} (u : Γ' ⟶ Γ) : u ≫ c.phi Γ = c.phi Γ' := by
  rw [Copow.phi, c.reidx_cocur, whiskerRight_snd_assoc]; rfl

theorem Copow.reidx_phiInv (c : Copow M M.I B Y) {Γ' Γ : V} (u : Γ' ⟶ Γ) :
    u ≫ c.phiInv Γ = c.phiInv Γ' := by
  rw [Copow.phiInv, M.reidx_cocur, whiskerRight_snd_assoc]; rfl

/-- Composing `phi` with a map out of `B · I` is `cocur` for the copower. -/
theorem Copow.phi_comp_cocur (c : Copow M M.I B Y) {Γ : V} {Q : M.Obj}
    (k : Γ ⊗ B ⟶ M.hom M.I Q) : M.comp (c.phi Γ) (M.cocur k) = c.cocur k := by
  rw [Copow.phi, c.cocur_comp, M.inn_cocur]

theorem Copow.phi_phiInv (c : Copow M M.I B Y) (Γ : V) :
    M.comp (c.phi Γ) (c.phiInv Γ) = toUnit Γ ≫ M.id Y := by
  rw [Copow.phiInv, c.phi_comp_cocur, c.cocur_inn]

theorem Copow.phiInv_phi (c : Copow M M.I B Y) (Γ : V) :
    M.comp (c.phiInv Γ) (c.phi Γ) = toUnit Γ ≫ M.id (M.cop B M.I) := by
  rw [Copow.phiInv, M.cocur_comp, Copow.phi, c.inn_cocur, M.cocur_inn]

/-- The Kleisli form `f°` of a map between copowers of `I` (proofs.md §8.4(c)).  It is an
element of `K_d(Γ ⊗ A; B)`. -/
def toK (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V} (f : Γ ⟶ M.hom X Y) :
    Γ ⊗ A ⟶ M.hom M.I (M.cop B M.I) :=
  M.comp (snd Γ A ≫ cX.inn) (fst Γ A ≫ M.comp f (cY.phi Γ))

/-- The map with a given Kleisli form. -/
def ofK (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (k : Γ ⊗ A ⟶ M.hom M.I (M.cop B M.I)) : Γ ⟶ M.hom X Y :=
  cX.cocur (M.comp k (cY.phiInv (Γ ⊗ A)))

theorem cocur_toK (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V} (f : Γ ⟶ M.hom X Y) :
    cX.cocur (toK cX cY f) = M.comp f (cY.phi Γ) :=
  cX.cocur_eta _

theorem toK_ofK (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (k : Γ ⊗ A ⟶ M.hom M.I (M.cop B M.I)) : toK cX cY (ofK cX cY k) = k := by
  rw [toK, ofK, M.reidx_comp, cY.reidx_phi, ← M.assoc, cX.inn_cocur, M.assoc, cY.phiInv_phi,
    M.comp_id]

theorem ofK_toK (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V} (f : Γ ⟶ M.hom X Y) :
    ofK cX cY (toK cX cY f) = f := by
  rw [ofK, toK, M.assoc, ← cY.reidx_phiInv (fst Γ A), ← M.reidx_comp, cX.cocur_eta, M.assoc,
    cY.phi_phiInv, M.comp_id]

/-- Two maps with the same Kleisli form are equal. -/
theorem toK_injective (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    {f f' : Γ ⟶ M.hom X Y} (h : toK cX cY f = toK cX cY f') : f = f' := by
  rw [← ofK_toK cX cY f, h, ofK_toK]

/-- (c): Kleisli forms commute with reindexing. -/
theorem toK_reidx (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ' Γ : V} (u : Γ' ⟶ Γ)
    (f : Γ ⟶ M.hom X Y) : toK cX cY (u ≫ f) = M.Kd.reidx (u ▷ A) (toK cX cY f) := by
  show _ = u ▷ A ≫ _
  simp only [toK, M.reidx_comp, whiskerRight_snd_assoc, whiskerRight_fst_assoc, cY.reidx_phi]

/-- (a): the identity has Kleisli form `⌈π₂⌉`. -/
theorem toK_id (cX : Copow M M.I A X) (Γ : V) :
    toK cX cX (toUnit Γ ≫ M.id X) = M.Kd.pure (snd Γ A) := by
  show _ = snd Γ A ≫ M.inn A M.I
  rw [toK, M.id_comp, Copow.phi, cX.inn_cocur]

end forms

/-! ## Iteration on maps between copowers -/

section iteration

variable {A A' B B' : V} {X X' Y Y' : M.Obj} (IT : IterOn M.Kd)

/-- The map `it(t)` with `it(t)° = (t°)‡` (proofs.md §8.4). -/
def it (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod Y X)) : Γ ⟶ M.hom X Y :=
  ofK cX cY (IT.iter (toK cX (cY.sum cX) t))

end iteration

end Model

end SSA
