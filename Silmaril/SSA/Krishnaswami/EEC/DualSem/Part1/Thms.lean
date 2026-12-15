module

public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.DualSem.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualSem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

section HEqVDef

variable {V : Type u} [Category.{v} V]

namespace HEqV

variable {X Y Z X' Y' Z' : V}

theorem comp {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEqV f f')
    (hg : HEqV g g') : HEqV (f ≫ g) (f' ≫ g') :=
  proof_comp hf hg

theorem id (h : X = X') : HEqV (𝟙 X) (𝟙 X') := by subst h; exact .rfl

/-- The explicit form: `f` is `f'` between two transports. -/
theorem eq_eqToHom {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEqV f f') :
    f = eqToHom h.src ≫ f' ≫ eqToHom h.tgt.symm := by
  obtain ⟨rfl, rfl, h⟩ := h
  cases h
  simp

end HEqV

end HEqVDef

section HEqVCartesian

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]

namespace HEqV

variable {X Y Z X' Y' Z' : V}

theorem lift {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : X ⟶ Z} {g' : X' ⟶ Z'} (hf : HEqV f f')
    (hg : HEqV g g') : HEqV (lift f g) (lift f' g') :=
  proof_lift hf hg

theorem toUnit (h : X = X') : HEqV (toUnit X) (toUnit X') := by subst h; exact .rfl

theorem fst (hX : X = X') (hY : Y = Y') : HEqV (fst X Y) (fst X' Y') := by
  subst hX; subst hY; exact .rfl

theorem snd (hX : X = X') (hY : Y = Y') : HEqV (snd X Y) (snd X' Y') := by
  subst hX; subst hY; exact .rfl

theorem unpair (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    HEqV (Interp.unpair X Y Z) (Interp.unpair X' Y' Z') := by
  subst hX; subst hY; subst hZ; exact .rfl

end HEqV

end HEqVCartesian

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace HEqV

variable {X Y Z X' Y' Z' : V}

theorem inl (hX : X = X') (hY : Y = Y') :
    HEqV (Distributive.inl X Y) (Distributive.inl X' Y') := by
  subst hX; subst hY; exact .rfl

theorem inr (hX : X = X') (hY : Y = Y') :
    HEqV (Distributive.inr X Y) (Distributive.inr X' Y') := by
  subst hX; subst hY; exact .rfl

theorem case {C C' : V} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⊗ Y ⟶ C}
    {f' : X' ⊗ Y' ⟶ C'} {g : X ⊗ Z ⟶ C} {g' : X' ⊗ Z' ⟶ C'} (hf : HEqV f f')
    (hg : HEqV g g') : HEqV (Distributive.case f g) (Distributive.case f' g') :=
  proof_case hX hY hZ hf hg

theorem abort (hX : X = X') (hY : Y = Y') :
    HEqV (Distributive.abort : X ⊗ 𝟘_ V ⟶ Y) (Distributive.abort : X' ⊗ 𝟘_ V ⟶ Y') := by
  subst hX; subst hY; exact .rfl

end HEqV

namespace Model

namespace HEqC

variable {M : Model V} {Γ Γ' : V} {P Q R P' Q' R' : M.Obj}

protected theorem rfl {f : Γ ⟶ M.hom P Q} : M.HEqC f f :=
  HEqC.proof_rfl

theorem eq {f f' : Γ ⟶ M.hom P Q} (h : M.HEqC f f') : f = f' := eq_of_heq h.heq

theorem symm {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} (h : M.HEqC f f') : M.HEqC f' f :=
  ⟨h.ctx.symm, h.src.symm, h.tgt.symm, h.heq.symm⟩

theorem trans {Γ'' : V} {P'' Q'' : M.Obj} {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'}
    {f'' : Γ'' ⟶ M.hom P'' Q''} (h : M.HEqC f f') (h' : M.HEqC f' f'') : M.HEqC f f'' :=
  ⟨h.ctx.trans h'.ctx, h.src.trans h'.src, h.tgt.trans h'.tgt, h.heq.trans h'.heq⟩

/-- The same statement in the dual model: source and target are exchanged. -/
theorem dual {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} (h : M.HEqC f f') :
    M.dual.HEqC (P := Q) (Q := P) (P' := Q') (Q' := P') f f' :=
  ⟨h.ctx, h.tgt, h.src, h.heq⟩

theorem ofDual {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'}
    (h : M.dual.HEqC (P := Q) (Q := P) (P' := Q') (Q' := P') f f') : M.HEqC f f' :=
  ⟨h.ctx, h.tgt, h.src, h.heq⟩

/-- A map of the computation category in a context is a map of `V`. -/
theorem toV {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} (h : M.HEqC f f') : HEqV f f' :=
  ⟨h.ctx, by rw [h.src, h.tgt], h.heq⟩

theorem ofV {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} (h : HEqV f f') (hP : P = P')
    (hQ : Q = Q') : M.HEqC f f' :=
  ⟨h.src, hP, hQ, h.heq⟩

theorem comp {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} {g : Γ ⟶ M.hom Q R}
    {g' : Γ' ⟶ M.hom Q' R'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (M.comp f g) (M.comp f' g') :=
  proof_comp hf hg

/-- Reindexing. -/
theorem precomp {X X' : V} {u : X ⟶ Γ} {u' : X' ⟶ Γ'} {f : Γ ⟶ M.hom P Q}
    {f' : Γ' ⟶ M.hom P' Q'} (hu : HEqV u u') (hf : M.HEqC f f') :
    M.HEqC (u ≫ f) (u' ≫ f') :=
  proof_precomp hu hf

theorem pair {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} {g : Γ ⟶ M.hom P R}
    {g' : Γ' ⟶ M.hom P' R'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (M.pair f g) (M.pair f' g') :=
  proof_pair hf hg

theorem copair {f : Γ ⟶ M.hom P R} {f' : Γ' ⟶ M.hom P' R'} {g : Γ ⟶ M.hom Q R}
    {g' : Γ' ⟶ M.hom Q' R'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (M.copair f g) (M.copair f' g') :=
  proof_copair hf hg

theorem cur {A A' : V} (hΓ : Γ = Γ') (hA : A = A') {f : Γ ⊗ A ⟶ M.hom P Q}
    {f' : Γ' ⊗ A' ⟶ M.hom P' Q'} (hf : M.HEqC f f') : M.HEqC (M.cur f) (M.cur f') :=
  proof_cur hΓ hA hf

theorem cocur {A A' : V} (hΓ : Γ = Γ') (hA : A = A') {f : Γ ⊗ A ⟶ M.hom P Q}
    {f' : Γ' ⊗ A' ⟶ M.hom P' Q'} (hf : M.HEqC f f') : M.HEqC (M.cocur f) (M.cocur f') :=
  proof_cocur hΓ hA hf

theorem id (hΓ : Γ = Γ') (hP : P = P') :
    M.HEqC (toUnit Γ ≫ M.id P) (toUnit Γ' ≫ M.id P') := by
  subst hΓ; subst hP; exact .rfl

theorem pfst (hΓ : Γ = Γ') (hP : P = P') (hQ : Q = Q') :
    M.HEqC (toUnit Γ ≫ M.pfst P Q) (toUnit Γ' ≫ M.pfst P' Q') := by
  subst hΓ; subst hP; subst hQ; exact .rfl

theorem psnd (hΓ : Γ = Γ') (hP : P = P') (hQ : Q = Q') :
    M.HEqC (toUnit Γ ≫ M.psnd P Q) (toUnit Γ' ≫ M.psnd P' Q') := by
  subst hΓ; subst hP; subst hQ; exact .rfl

theorem cinl (hΓ : Γ = Γ') (hP : P = P') (hQ : Q = Q') :
    M.HEqC (toUnit Γ ≫ M.cinl P Q) (toUnit Γ' ≫ M.cinl P' Q') := by
  subst hΓ; subst hP; subst hQ; exact .rfl

theorem cinr (hΓ : Γ = Γ') (hP : P = P') (hQ : Q = Q') :
    M.HEqC (toUnit Γ ≫ M.cinr P Q) (toUnit Γ' ≫ M.cinr P' Q') := by
  subst hΓ; subst hP; subst hQ; exact .rfl

theorem bang (hΓ : Γ = Γ') (hP : P = P') :
    M.HEqC (toUnit Γ ≫ M.bang P) (toUnit Γ' ≫ M.bang P') := by
  subst hΓ; subst hP; exact .rfl

theorem init (hΓ : Γ = Γ') (hQ : Q = Q') :
    M.HEqC (toUnit Γ ≫ M.init Q) (toUnit Γ' ≫ M.init Q') := by
  subst hΓ; subst hQ; exact .rfl

theorem ev {A A' : V} (hA : A = A') (hQ : Q = Q') : M.HEqC (M.ev A Q) (M.ev A' Q') := by
  subst hA; subst hQ; exact .rfl

theorem inn {A A' : V} (hA : A = A') (hP : P = P') : M.HEqC (M.inn A P) (M.inn A' P') := by
  subst hA; subst hP; exact .rfl

theorem case {A A' B B' : V} (hΓ : Γ = Γ') (hA : A = A') (hB : B = B')
    {f : Γ ⊗ A ⟶ M.hom P Q} {f' : Γ' ⊗ A' ⟶ M.hom P' Q'} {g : Γ ⊗ B ⟶ M.hom P Q}
    {g' : Γ' ⊗ B' ⟶ M.hom P' Q'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (Distributive.case f g) (Distributive.case f' g') :=
  proof_case hΓ hA hB hf hg

theorem abort (hΓ : Γ = Γ') (hP : P = P') (hQ : Q = Q') :
    M.HEqC (Distributive.abort : Γ ⊗ 𝟘_ V ⟶ M.hom P Q)
      (Distributive.abort : Γ' ⊗ 𝟘_ V ⟶ M.hom P' Q') := by
  subst hΓ; subst hP; subst hQ; exact .rfl

/-- `it` depends only on the map and on the two copower structures. -/
theorem it (IT : IterOn M.Kd) {A A' B B' : V} {X X' Y Y' : M.Obj} (hA : A = A') (hB : B = B')
    (hY : Y = Y') {cX : Copow M M.I A X} {cX' : Copow M M.I A' X'} {cY : Copow M M.I B Y}
    {cY' : Copow M M.I B' Y'} (hcX : HEq cX cX') (hcY : HEq cY cY')
    {t : Γ ⟶ M.hom X (M.coprod Y X)} {t' : Γ' ⟶ M.hom X' (M.coprod Y' X')}
    (ht : M.HEqC t t') : M.HEqC (Model.it IT cX cY t) (Model.it IT cX' cY' t') :=
  proof_it IT hA hB hY hcX hcY ht

end HEqC

/-! ### Copower structures -/

theorem Copow.free_heq (M : Model V) (P : M.Obj) {A A' : V} (h : A = A') :
    HEq (Copow.free M P A) (Copow.free M P A') :=
  Copow.proof_free_heq M P h

theorem Copow.sum_heq {M : Model V} {P : M.Obj} {A₁ A₁' A₂ A₂' : V} {X₁ X₁' X₂ X₂' : M.Obj}
    (hA₁ : A₁ = A₁') (hA₂ : A₂ = A₂') (hX₁ : X₁ = X₁') (hX₂ : X₂ = X₂')
    {c₁ : Copow M P A₁ X₁} {c₁' : Copow M P A₁' X₁'} {c₂ : Copow M P A₂ X₂}
    {c₂' : Copow M P A₂' X₂'} (h₁ : HEq c₁ c₁') (h₂ : HEq c₂ c₂') :
    HEq (c₁.sum c₂) (c₁'.sum c₂') :=
  Copow.proof_sum_heq hA₁ hA₂ hX₁ hX₂ h₁ h₂

end Model

namespace ElgotModel

@[simp] theorem dual_toModel (M : ElgotModel V) : M.dual.toModel = M.toModel.dual :=
  proof_dual_toModel M

@[simp] theorem dual_itD (M : ElgotModel V) : M.dual.itD = M.itL :=
  proof_dual_itD M

@[simp] theorem dual_itL (M : ElgotModel V) : M.dual.itL = M.itD :=
  proof_dual_itL M

end ElgotModel

namespace EEC

/-! ## Types in the dual model -/

section Types

variable {B : Type}

/-- The denotation of a data type does not depend on the model: it is the denotation of the
type in `V` (proofs.md §8.4). -/
theorem vty_ofTy (M : Model V) (base : B → V) : (A : Ty B) → vty M base (ofTy A) = A.interp base :=
  proof_vty_ofTy M base

/-- A data type has the same denotation in the dual model. -/
theorem vty_ofTy_dual (M : Model V) (base : B → V) (A : Ty B) :
    vty M.dual base (ofTy A) = vty M base (ofTy A) :=
  (vty_ofTy M.dual base A).trans (vty_ofTy M base A).symm

/-- `⟦A⟧` in `M⋆` is `⟦Aᵛ⟧` in `M` (proofs.md §8.4). -/
theorem vty_dual (M : Model V) (base : B → V) : (A : VTy B) → vty M.dual base A = vty M base A.dv :=
  proof_vty_dual M base
/-- `⟦P⟧` in `M⋆` is `⟦Pᶜ⟧` in `M` (proofs.md §8.4). -/
theorem cty_dual (M : Model V) (base : B → V) :
    (P : CTy B) → (cty M.dual base P : M.Obj) = cty M base P.dc :=
  proof_cty_dual M base

/-- The copower structure of a returner type in `M⋆` is the power structure of its label type
in `M` (proofs.md §8.8: "`φ` in `M⋆` is built as `ψ` in `M`"). -/
theorem retCopow_dual (M : Model V) (base : B → V) :
    (S : RTy B) → HEq (retCopow M.dual base S) (labCopow M base S.dl) :=
  proof_retCopow_dual M base

/-- The power structure of a label type in `M⋆` is the copower structure of its returner type
in `M`. -/
theorem labCopow_dual (M : Model V) (base : B → V) :
    (L : LTy B) → HEq (labCopow M.dual base L) (retCopow M base L.dr) :=
  proof_labCopow_dual M base

end Types

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-! ## The dual interpretation -/

/-- The interpretation in the dual model: the same base types and pure instructions, and the
two interpretations of each effectful instruction exchanged (proofs.md §8.3).  The maps are
transported along `vty_ofTy_dual`. -/
def dual : Interp S M.dual where
  base := I.base
  pop p :=
    cast (congrArg₂ (fun X Y : V => (X ⟶ Y)) (vty_ofTy_dual M.toModel I.base (S.psrc p)).symm
      (vty_ofTy_dual M.toModel I.base (S.ptrg p)).symm) (I.pop p)
  eopD f :=
    cast (congrArg₂ (fun X Y : V => (X ⟶ M.hom (M.pow Y M.R) M.R))
      (vty_ofTy_dual M.toModel I.base (S.esrc f)).symm
      (vty_ofTy_dual M.toModel I.base (S.etrg f)).symm) (I.eopL f)
  eopL f :=
    cast (congrArg₂ (fun X Y : V => (X ⟶ M.hom M.I (M.cop Y M.I)))
      (vty_ofTy_dual M.toModel I.base (S.esrc f)).symm
      (vty_ofTy_dual M.toModel I.base (S.etrg f)).symm) (I.eopD f)

@[simp] theorem dual_base : I.dual.base = I.base := rfl

theorem dual_pop (p : S.POp) : HEqV (I.dual.pop p) (I.pop p) :=
  ⟨vty_ofTy_dual M.toModel I.base _, vty_ofTy_dual M.toModel I.base _, cast_heq _ _⟩

theorem dual_eopD (f : S.EOp) :
    M.HEqC (P := M.pow (I.dual.vt (ofTy (S.etrg f))) M.R) (Q := M.R) (I.dual.eopD f)
      (I.eopL f) :=
  ⟨vty_ofTy_dual M.toModel I.base _,
    congrArg (fun Y => M.pow Y M.R) (vty_ofTy_dual M.toModel I.base _), rfl, cast_heq _ _⟩

theorem dual_eopL (f : S.EOp) :
    M.HEqC (P := M.I) (Q := M.cop (I.dual.vt (ofTy (S.etrg f))) M.I) (I.dual.eopL f)
      (I.eopD f) :=
  ⟨vty_ofTy_dual M.toModel I.base _, rfl,
    congrArg (fun Y => M.cop Y M.I) (vty_ofTy_dual M.toModel I.base _), cast_heq _ _⟩

/-! ## The objects denoted in the dual model -/

/-- `⟦A⟧` in `M⋆` is `⟦Aᵛ⟧` in `M`. -/
theorem vt_dual (A : VTy S.Base) : I.dual.vt A = I.vt A.dv := vty_dual M.toModel I.base A

/-- `⟦P⟧` in `M⋆` is `⟦Pᶜ⟧` in `M`. -/
theorem ct_dual (P : CTy S.Base) : (I.dual.ct P : M.Obj) = I.ct P.dc :=
  cty_dual M.toModel I.base P

/-- `Δ̄` in `M⋆` is `⟦Δᶜ⟧` in `M`. -/
theorem stp_dual : (Δ : Stoup S) → (I.dual.stp Δ : M.Obj) = I.ct (Stoup.dc Δ)
  | none => rfl
  | some P => I.ct_dual P

theorem itAt_rfl {S₁ S₂ : RTy S.Base} {Γ : V}
    (t : Γ ⟶ M.hom (I.ct S₁.toC) (M.coprod (I.ct S₂.toC) (I.ct S₁.toC))) :
    I.itAt rfl rfl t = I.it S₁ S₂ t := rfl

theorem fxAt_rfl {L L' : LTy S.Base} {Γ : V}
    (t : Γ ⟶ M.hom (M.prod (I.ct L.toC) (I.ct L'.toC)) (I.ct L'.toC)) :
    I.fxAt rfl rfl t = I.fx L L' t := rfl

theorem popAt_heq (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) : HEqV (I.popAt p hA hB) (I.pop p) := by
  subst hA; subst hB; exact .rfl

theorem eopDAt_heq (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) : M.HEqC (I.eopDAt f hA hB) (I.eopD f) := by
  subst hA; subst hB; exact .rfl

theorem eopLAt_heq (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) : M.HEqC (I.eopLAt f hA hB) (I.eopL f) := by
  subst hA; subst hB; exact .rfl

theorem retAt_heq {R : RTy S.Base} {P : CTy S.Base} (h : R.toC = P) :
    HEq (I.retAt h) (I.ret R) := by
  subst h; rfl

theorem labAt_heq {L : LTy S.Base} {P : CTy S.Base} (h : L.toC = P) :
    HEq (I.labAt h) (I.lab L) := by
  subst h; rfl

section AtSem

variable {Γ : Ctx S} {Δ : Stoup S}

theorem interpV_popAt (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) :
    I.interpV (Val.popAt p hA hB v) = I.interpV v ≫ I.popAt p hA hB := by
  subst hA; subst hB; rfl

theorem interpC_opdAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) :
    I.interpC (Cmp.opdAt f hA hB v) = I.interpV v ≫ I.eopDAt f hA hB := by
  subst hA; subst hB; rfl

theorem interpC_oplAt (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) (t : Cmp S Γ Δ (.arr B .ans)) :
    I.interpC (Cmp.oplAt f hA hB v t) =
      M.comp (I.interpC t) (I.interpV v ≫ I.eopLAt f hA hB) := by
  subst hA; subst hB; rfl

theorem interpC_iterAt {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base} (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁) (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) :
    I.interpC (Cmp.iterAt h₁ h₂ s t) =
      M.comp (I.interpC s) (I.itAt h₁ h₂ (I.interpC t)) := by
  subst h₁; subst h₂; rfl

theorem interpC_fixAt {L L' : LTy S.Base} {P Q : CTy S.Base} (hL : L.toC = P) (hM : L'.toC = Q)
    (s : Cmp S Γ Δ P) (t : Cmp S Γ (some (.with_ P Q)) Q) :
    I.interpC (Cmp.fixAt hL hM s t) =
      M.comp (I.interpC s) (I.fxAt hL hM (I.interpC t)) := by
  subst hL; subst hM; rfl

end AtSem

section Main

variable {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {Q : CTy S.Base}

/-- The objects of maps on the two sides of Theorem 8.8 for computations. -/
theorem hom_dual (Δ : Stoup S) (Q : CTy S.Base) :
    M.hom (I.dual.ct Q) (I.dual.stp Δ) = M.hom (I.ct Q.dc) (I.ct (Stoup.dc Δ)) := by
  rw [I.ct_dual Q, I.stp_dual Δ]

end Main

/-! ## The corollary: `M⋆⋆` is `M` -/

/-- Two interpretations with the same base types and the same interpretations of the
instructions are equal. -/
theorem ext_heq {I J : Interp S M} (hb : I.base = J.base)
    (hp : ∀ p, HEq (I.pop p) (J.pop p)) (hd : ∀ f, HEq (I.eopD f) (J.eopD f))
    (hl : ∀ f, HEq (I.eopL f) (J.eopL f)) : I = J :=
  proof_ext_heq hb hp hd hl

/-- The dual of the dual interpretation is the interpretation (`M.dual.dual` is `M` by `rfl`). -/
theorem dual_dual : I.dual.dual = I :=
  ext_heq rfl (fun _ => (cast_heq _ _).trans (cast_heq _ _))
    (fun _ => (cast_heq _ _).trans (cast_heq _ _)) (fun _ => (cast_heq _ _).trans (cast_heq _ _))

section Corollary

variable {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {Q : CTy S.Base}

/-- `⟦A⟧` in `M` is `⟦Aᵛ⟧` in `M⋆`. -/
theorem vt_dual' (A : VTy S.Base) : I.vt A = I.dual.vt A.dv := by
  have h := I.dual.vt_dual A
  rwa [I.dual_dual] at h

/-- `⟦P⟧` in `M` is `⟦Pᶜ⟧` in `M⋆`. -/
theorem ct_dual' (P : CTy S.Base) : I.ct P = (I.dual.ct P.dc : M.Obj) := by
  have h := I.dual.ct_dual P
  rwa [I.dual_dual] at h

/-- `Δ̄` in `M` is `⟦Δᶜ⟧` in `M⋆`. -/
theorem stp_dual' (Δ : Stoup S) : I.stp Δ = (I.dual.ct (Stoup.dc Δ) : M.Obj) := by
  have h := I.dual.stp_dual Δ
  rwa [I.dual_dual] at h

end Corollary

end Interp

end EEC

end SSA
