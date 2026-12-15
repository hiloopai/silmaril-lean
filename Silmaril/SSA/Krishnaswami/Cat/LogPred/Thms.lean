module

public import Silmaril.SSA.Krishnaswami.Cat.LogPred.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Cat.LogPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/LogPred.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.tensor_whiskerLeft MonoidalCategory.comp_whiskerRight
  MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc

namespace Distributive

/-- A case analysis whose branches are case analyses is one case analysis on `pack`. -/
theorem case_case_pack {X X₁ X₂ Y₁ Y₂ Z₁ Z₂ C : V} (s₁ : X ⊗ X₁ ⟶ Y₁ ⊕ₒ Y₂)
    (s₂ : X ⊗ X₂ ⟶ Z₁ ⊕ₒ Z₂) (f₁ : (X ⊗ X₁) ⊗ Y₁ ⟶ C) (f₂ : (X ⊗ X₁) ⊗ Y₂ ⟶ C)
    (g₁ : (X ⊗ X₂) ⊗ Z₁ ⟶ C) (g₂ : (X ⊗ X₂) ⊗ Z₂ ⟶ C) :
    case (lift (𝟙 _) s₁ ≫ case f₁ f₂) (lift (𝟙 _) s₂ ≫ case g₁ g₂) =
      lift (𝟙 _) (pack s₁ s₂) ≫
        case (case (snd _ _ ≫ f₁) (snd _ _ ≫ g₁)) (case (snd _ _ ≫ f₂) (snd _ _ ≫ g₂)) :=
  proof_case_case_pack s₁ s₂ f₁ f₂ g₁ g₂

/-- A case analysis in a context that ignores the context is a copairing. -/
theorem lift_case_snd {Γ Δ A B C : V} (u : Γ ⟶ Δ) (s : Γ ⟶ A ⊕ₒ B) (f : A ⟶ C) (g : B ⟶ C) :
    lift u s ≫ case (snd Δ A ≫ f) (snd Δ B ≫ g) = s ≫ desc f g :=
  proof_lift_case_snd u s f g

end Distributive

namespace Model

/-- Reindexing commutes with composition with a map that does not depend on the context. -/
theorem reidx_comp_unit (N : Model V) {Y X : V} {P Q R : N.Obj} (u : Y ⟶ X) (p : X ⟶ N.hom P Q)
    (k : 𝟙_ V ⟶ N.hom Q R) : N.comp (u ≫ p) (toUnit Y ≫ k) = u ≫ N.comp p (toUnit X ≫ k) :=
  proof_reidx_comp_unit N u p k

/-- Case analysis commutes with composition with a map that does not depend on the context. -/
theorem case_comp_unit (N : Model V) {X X₁ X₂ : V} {P Q R : N.Obj} (q₁ : X ⊗ X₁ ⟶ N.hom P Q)
    (q₂ : X ⊗ X₂ ⟶ N.hom P Q) (k : 𝟙_ V ⟶ N.hom Q R) :
    Distributive.case (N.comp q₁ (toUnit _ ≫ k)) (N.comp q₂ (toUnit _ ≫ k)) =
      N.comp (Distributive.case q₁ q₂) (toUnit _ ≫ k) :=
  proof_case_comp_unit N q₁ q₂ k

namespace Code

variable {N : Model V}

/-! ## Closure properties -/

/-- (R) The predicate is closed under reindexing. -/
theorem pred_reidx : {P : N.Obj} → (c : Code N P) → {X Y : V} → (u : Y ⟶ X) →
    {p : X ⟶ N.hom N.I P} → c.pred X p → c.pred Y (u ≫ p) :=
  @proof_pred_reidx V _ _ _ N

/-- (Z) Over a context with a map to `𝟘`, every element is in the predicate. -/
theorem pred_of_zero : {P : N.Obj} → (c : Code N P) → {X : V} → (z : X ⟶ 𝟘_ V) →
    (p : X ⟶ N.hom N.I P) → c.pred X p :=
  @proof_pred_of_zero V _ _ _ N

/-- (C) The predicate is closed under case analysis on the last variable of the context. -/
theorem pred_case : {P : N.Obj} → (c : Code N P) → {X X₁ X₂ : V} →
    {q₁ : X ⊗ X₁ ⟶ N.hom N.I P} → {q₂ : X ⊗ X₂ ⟶ N.hom N.I P} →
    c.pred (X ⊗ X₁) q₁ → c.pred (X ⊗ X₂) q₂ →
    c.pred (X ⊗ (X₁ ⊕ₒ X₂)) (Distributive.case q₁ q₂) :=
  @proof_pred_case V _ _ _ N

/-- (C), with a scrutinee: a case analysis on a value whose branches are in the predicate is in
the predicate. -/
theorem pred_lift_case {P : N.Obj} (c : Code N P) {X X₁ X₂ : V} (s : X ⟶ X₁ ⊕ₒ X₂)
    {q₁ : X ⊗ X₁ ⟶ N.hom N.I P} {q₂ : X ⊗ X₂ ⟶ N.hom N.I P} (h₁ : c.pred (X ⊗ X₁) q₁)
    (h₂ : c.pred (X ⊗ X₂) q₂) : c.pred X (lift (𝟙 X) s ≫ Distributive.case q₁ q₂) :=
  proof_pred_lift_case c s h₁ h₂

end Code

variable {N : Model V}

namespace Pres

variable {P Q R : N.Obj} {c : Code N P} {d : Code N Q} {e : Code N R} {Γ : V}

theorem id (c : Code N P) (Γ : V) : Pres c c (toUnit Γ ≫ N.id P) := by
  constructor
  intro X σ p hp
  simpa [N.comp_id] using hp

theorem comp {f : Γ ⟶ N.hom P Q} {g : Γ ⟶ N.hom Q R} (hf : Pres c d f) (hg : Pres d e g) :
    Pres c e (N.comp f g) :=
  proof_comp hf hg

theorem reidx {Γ' : V} (u : Γ' ⟶ Γ) {f : Γ ⟶ N.hom P Q} (hf : Pres c d f) :
    Pres c d (u ≫ f) :=
  proof_reidx u hf

/-- Case analysis on a value. -/
theorem lift_case {A B : V} (s : Γ ⟶ A ⊕ₒ B) {f₁ : Γ ⊗ A ⟶ N.hom P Q}
    {f₂ : Γ ⊗ B ⟶ N.hom P Q} (h₁ : Pres c d f₁) (h₂ : Pres c d f₂) :
    Pres c d (lift (𝟙 Γ) s ≫ Distributive.case f₁ f₂) :=
  proof_lift_case s h₁ h₂

/-- Over a context with a map to `𝟘`, every map preserves the predicate. -/
theorem of_zero (z : Γ ⟶ 𝟘_ V) (f : Γ ⟶ N.hom P Q) : Pres c d f :=
  ⟨fun σ _ _ => Code.pred_of_zero d (σ ≫ z) _⟩

/-- Every map into an object with the trivial code preserves the predicate. -/
theorem triv (f : Γ ⟶ N.hom P Q) : Pres c (.triv Q) f := ⟨fun _ _ _ => trivial⟩

/-- Pairing with a value. -/
theorem inn {A : V} (a : Γ ⟶ A) : Pres c (.tensor A c) (a ≫ N.inn A P) := by
  constructor
  intro X σ p hp
  exact ⟨σ ≫ a, p, hp, by rw [Category.assoc]⟩

/-- Unpacking a pair. -/
theorem cocur {A : V} {u : Γ ⊗ A ⟶ N.hom P Q} (hu : Pres c d u) :
    Pres (.tensor A c) d (N.cocur u) :=
  proof_cocur hu

/-- Abstraction of a value. -/
theorem cur {A : V} {t : Γ ⊗ A ⟶ N.hom P Q} (ht : Pres c d t) : Pres c (.arr A d) (N.cur t) :=
  proof_cur ht

/-- Application to a value. -/
theorem ev {A : V} (a : Γ ⟶ A) : Pres (.arr A c) c (a ≫ N.ev A P) :=
  proof_ev a

theorem pair {f : Γ ⟶ N.hom P Q} {g : Γ ⟶ N.hom P R} (hf : Pres c d f) (hg : Pres c e g) :
    Pres c (.with_ d e) (N.pair f g) :=
  proof_pair hf hg

theorem pfst (c : Code N P) (d : Code N Q) (Γ : V) :
    Pres (.with_ c d) c (toUnit Γ ≫ N.pfst P Q) := by
  constructor
  intro X σ q hq
  simpa using hq.1

theorem psnd (c : Code N P) (d : Code N Q) (Γ : V) :
    Pres (.with_ c d) d (toUnit Γ ≫ N.psnd P Q) := by
  constructor
  intro X σ q hq
  simpa using hq.2

theorem cinl (c : Code N P) (d : Code N Q) (Γ : V) :
    Pres c (.oplus c d) (toUnit Γ ≫ N.cinl P Q) :=
  proof_cinl c d Γ

theorem cinr (c : Code N P) (d : Code N Q) (Γ : V) :
    Pres d (.oplus c d) (toUnit Γ ≫ N.cinr P Q) :=
  proof_cinr c d Γ

/-- Case analysis on a coproduct of the computation category. -/
theorem copair {f : Γ ⟶ N.hom P R} {g : Γ ⟶ N.hom Q R} (hf : Pres c e f) (hg : Pres d e g) :
    Pres (.oplus c d) e (N.copair f g) :=
  proof_copair hf hg

/-- A map out of the initial object. -/
theorem init (d : Code N Q) (f : Γ ⟶ N.hom N.empty Q) : Pres .empty d f :=
  proof_init d f

end Pres

theorem Copow.Good.free (N : Model V) (A : V) :
    (Copow.free N N.I A).Good (.tensor A .one) :=
  Copow.Good.proof_free N A

theorem Copow.Good.sum {A₁ A₂ : V} {X₁ X₂ : N.Obj} {c₁ : Copow N N.I A₁ X₁}
    {c₂ : Copow N N.I A₂ X₂} {k₁ : Code N X₁} {k₂ : Code N X₂} (h₁ : c₁.Good k₁)
    (h₂ : c₂.Good k₂) : (c₁.sum c₂).Good (.oplus k₁ k₂) :=
  Copow.Good.proof_sum h₁ h₂

theorem Copow.Good.zero (N : Model V) : (Copow.zero N N.I).Good .empty :=
  Copow.Good.proof_zero N

/-- A map between good copowers of `I` that preserves the predicate has a pure Kleisli form. -/
theorem toK_pure_of_pres {A B : V} {X Y : N.Obj} {cX : Copow N N.I A X} {cY : Copow N N.I B Y}
    {kX : Code N X} {kY : Code N Y} (hX : cX.Good kX) (hY : cY.Good kY) {Γ : V}
    {f : Γ ⟶ N.hom X Y} (hf : Pres kX kY f) : ∃ w : Γ ⊗ A ⟶ B, toK cX cY f = N.Kd.pure w :=
  proof_toK_pure_of_pres hX hY hf

end Model

end SSA
