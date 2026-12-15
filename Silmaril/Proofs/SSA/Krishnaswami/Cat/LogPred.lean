module

public import Silmaril.SSA.Krishnaswami.Cat.LogPred.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/LogPred.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.tensor_whiskerLeft MonoidalCategory.comp_whiskerRight
  MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc

namespace Distributive

theorem proof_case_case_pack {X X₁ X₂ Y₁ Y₂ Z₁ Z₂ C : V} (s₁ : X ⊗ X₁ ⟶ Y₁ ⊕ₒ Y₂)
    (s₂ : X ⊗ X₂ ⟶ Z₁ ⊕ₒ Z₂) (f₁ : (X ⊗ X₁) ⊗ Y₁ ⟶ C) (f₂ : (X ⊗ X₁) ⊗ Y₂ ⟶ C)
    (g₁ : (X ⊗ X₂) ⊗ Z₁ ⟶ C) (g₂ : (X ⊗ X₂) ⊗ Z₂ ⟶ C) :
    case (lift (𝟙 _) s₁ ≫ case f₁ f₂) (lift (𝟙 _) s₂ ≫ case g₁ g₂) =
      lift (𝟙 _) (pack s₁ s₂) ≫
        case (case (snd _ _ ≫ f₁) (snd _ _ ≫ g₁)) (case (snd _ _ ≫ f₂) (snd _ _ ≫ g₂)) := by
  apply case_ext
  · rw [inl_case, comp_lift_assoc, pack, inl_case, Category.comp_id]
    have h : lift (fst (X ⊗ X₁) (Y₁ ⊕ₒ Y₂) ≫ X ◁ inl X₁ X₂)
        (case (inl ((X ⊗ X₁) ⊗ Y₁) ((X ⊗ X₂) ⊗ Z₁) ≫ inl _ _)
          (inl ((X ⊗ X₁) ⊗ Y₂) ((X ⊗ X₂) ⊗ Z₂) ≫ inr _ _)) ≫
        case (case (snd _ _ ≫ f₁) (snd _ _ ≫ g₁)) (case (snd _ _ ≫ f₂) (snd _ _ ≫ g₂)) =
        case f₁ f₂ := by
      apply case_ext <;> simp
    rw [← h]
    simp
  · rw [inr_case, comp_lift_assoc, pack, inr_case, Category.comp_id]
    have h : lift (fst (X ⊗ X₂) (Z₁ ⊕ₒ Z₂) ≫ X ◁ inr X₁ X₂)
        (case (inr ((X ⊗ X₁) ⊗ Y₁) ((X ⊗ X₂) ⊗ Z₁) ≫ inl _ _)
          (inr ((X ⊗ X₁) ⊗ Y₂) ((X ⊗ X₂) ⊗ Z₂) ≫ inr _ _)) ≫
        case (case (snd _ _ ≫ f₁) (snd _ _ ≫ g₁)) (case (snd _ _ ≫ f₂) (snd _ _ ≫ g₂)) =
        case g₁ g₂ := by
      apply case_ext <;> simp
    rw [← h]
    simp

theorem proof_lift_case_snd {Γ Δ A B C : V} (u : Γ ⟶ Δ) (s : Γ ⟶ A ⊕ₒ B) (f : A ⟶ C) (g : B ⟶ C) :
    lift u s ≫ case (snd Δ A ≫ f) (snd Δ B ≫ g) = s ≫ desc f g := by
  have h : case (snd Δ A ≫ f) (snd Δ B ≫ g) = snd Δ (A ⊕ₒ B) ≫ desc f g := by
    apply case_ext <;> simp
  rw [h, lift_snd_assoc]

end Distributive

namespace Model

theorem proof_reidx_comp_unit (N : Model V) {Y X : V} {P Q R : N.Obj} (u : Y ⟶ X) (p : X ⟶ N.hom P Q)
    (k : 𝟙_ V ⟶ N.hom Q R) : N.comp (u ≫ p) (toUnit Y ≫ k) = u ≫ N.comp p (toUnit X ≫ k) := by
  simp [N.reidx_comp]

theorem proof_case_comp_unit (N : Model V) {X X₁ X₂ : V} {P Q R : N.Obj} (q₁ : X ⊗ X₁ ⟶ N.hom P Q)
    (q₂ : X ⊗ X₂ ⟶ N.hom P Q) (k : 𝟙_ V ⟶ N.hom Q R) :
    Distributive.case (N.comp q₁ (toUnit _ ≫ k)) (N.comp q₂ (toUnit _ ≫ k)) =
      N.comp (Distributive.case q₁ q₂) (toUnit _ ≫ k) := by
  apply Distributive.case_ext <;> simp [N.reidx_comp]

namespace Code

variable {N : Model V}

theorem proof_pred_reidx : {P : N.Obj} → (c : Code N P) → {X Y : V} → (u : Y ⟶ X) →
    {p : X ⟶ N.hom N.I P} → c.pred X p → c.pred Y (u ≫ p)
  | _, .one, X, Y, u, p, h => by
    simp only [pred] at h ⊢
    rw [h]; simp
  | _, .tensor A c, X, Y, u, p, h => by
    obtain ⟨a, p', hp', rfl⟩ := h
    exact ⟨u ≫ a, u ≫ p', proof_pred_reidx c u hp', by rw [N.reidx_comp, Category.assoc]⟩
  | _, .oplus c d, X, Y, u, p, h => by
    obtain ⟨X₁, X₂, s, p₁, p₂, h₁, h₂, rfl⟩ := h
    refine ⟨X₁, X₂, u ≫ s, u ▷ X₁ ≫ p₁, u ▷ X₂ ≫ p₂, proof_pred_reidx c _ h₁, proof_pred_reidx d _ h₂, ?_⟩
    rw [N.proof_reidx_comp_unit, N.proof_reidx_comp_unit, ← Distributive.whiskerRight_case]
    simp
  | _, .empty, X, Y, u, p, h => by
    obtain ⟨z⟩ := h
    exact ⟨u ≫ z⟩
  | _, .arr A c, X, Y, u, p, h => by
    simp only [pred] at h ⊢
    have := proof_pred_reidx c (u ▷ A) h
    simpa [N.reidx_comp] using this
  | _, .with_ c d, X, Y, u, p, h => by
    simp only [pred] at h ⊢
    have h₁ := proof_pred_reidx c u h.1
    have h₂ := proof_pred_reidx d u h.2
    simp only [N.reidx_comp, comp_toUnit_assoc] at h₁ h₂
    exact ⟨h₁, h₂⟩
  | _, .triv _, _, _, _, _, _ => trivial

theorem proof_pred_of_zero : {P : N.Obj} → (c : Code N P) → {X : V} → (z : X ⟶ 𝟘_ V) →
    (p : X ⟶ N.hom N.I P) → c.pred X p
  | _, .one, _, z, _ => Distributive.hom_ext_of_zero z _ _
  | _, .tensor A c, _, z, _ =>
    ⟨z ≫ Distributive.fromZero _, z ≫ Distributive.fromZero _, proof_pred_of_zero c z _,
      Distributive.hom_ext_of_zero z _ _⟩
  | _, .oplus c d, _, z, _ =>
    ⟨𝟘_ V, 𝟘_ V, z ≫ Distributive.fromZero _, fst _ _ ≫ z ≫ Distributive.fromZero _,
      fst _ _ ≫ z ≫ Distributive.fromZero _, proof_pred_of_zero c (fst _ _ ≫ z) _,
      proof_pred_of_zero d (fst _ _ ≫ z) _, Distributive.hom_ext_of_zero z _ _⟩
  | _, .empty, _, z, _ => ⟨z⟩
  | _, .arr A c, _, z, _ => proof_pred_of_zero c (fst _ _ ≫ z) _
  | _, .with_ c d, _, z, _ => ⟨proof_pred_of_zero c z _, proof_pred_of_zero d z _⟩
  | _, .triv _, _, _, _ => trivial

theorem proof_pred_case : {P : N.Obj} → (c : Code N P) → {X X₁ X₂ : V} →
    {q₁ : X ⊗ X₁ ⟶ N.hom N.I P} → {q₂ : X ⊗ X₂ ⟶ N.hom N.I P} →
    c.pred (X ⊗ X₁) q₁ → c.pred (X ⊗ X₂) q₂ →
    c.pred (X ⊗ (X₁ ⊕ₒ X₂)) (Distributive.case q₁ q₂)
  | _, .one, X, X₁, X₂, q₁, q₂, h₁, h₂ => by
    simp only [pred] at h₁ h₂ ⊢
    rw [h₁, h₂]
    apply Distributive.case_ext <;> simp
  | _, .tensor A c, X, X₁, X₂, _, _, h₁, h₂ => by
    obtain ⟨a₁, q₁', hq₁, rfl⟩ := h₁
    obtain ⟨a₂, q₂', hq₂, rfl⟩ := h₂
    refine ⟨Distributive.case a₁ a₂, Distributive.case q₁' q₂', proof_pred_case c hq₁ hq₂, ?_⟩
    apply Distributive.case_ext <;> simp [N.reidx_comp]
  | _, .oplus c d, X, X₁, X₂, _, _, h₁, h₂ => by
    obtain ⟨Y₁, Y₂, s₁, r₁, r₂, hr₁, hr₂, rfl⟩ := h₁
    obtain ⟨Z₁, Z₂, s₂, r₁', r₂', hr₁', hr₂', rfl⟩ := h₂
    refine ⟨_, _, Distributive.pack s₁ s₂,
      Distributive.case (snd _ _ ≫ r₁) (snd _ _ ≫ r₁'),
      Distributive.case (snd _ _ ≫ r₂) (snd _ _ ≫ r₂'),
      proof_pred_case c (proof_pred_reidx c _ hr₁) (proof_pred_reidx c _ hr₁'),
      proof_pred_case d (proof_pred_reidx d _ hr₂) (proof_pred_reidx d _ hr₂'), ?_⟩
    rw [Distributive.proof_case_case_pack, ← N.proof_case_comp_unit, ← N.proof_case_comp_unit,
      N.proof_reidx_comp_unit, N.proof_reidx_comp_unit, N.proof_reidx_comp_unit, N.proof_reidx_comp_unit]
  | _, .empty, _, _, _, _, _, ⟨z₁⟩, ⟨z₂⟩ => ⟨Distributive.case z₁ z₂⟩
  | _, .arr A (P := P) c, X, X₁, X₂, q₁, q₂, h₁, h₂ => by
    simp only [pred] at h₁ h₂ ⊢
    have key := proof_pred_reidx c
      (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst (X ⊗ (X₁ ⊕ₒ X₂)) A ≫ snd _ _))
      (proof_pred_case c
        (proof_pred_reidx c (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst (X ⊗ A) X₁ ≫ snd _ _)) h₁)
        (proof_pred_reidx c (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst (X ⊗ A) X₂ ≫ snd _ _)) h₂))
    have e : Distributive.case
        (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst (X ⊗ A) X₁ ≫ snd _ _) ≫
          N.comp (fst (X ⊗ X₁) A ≫ q₁) (snd (X ⊗ X₁) A ≫ N.ev A P))
        (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst (X ⊗ A) X₂ ≫ snd _ _) ≫
          N.comp (fst (X ⊗ X₂) A ≫ q₂) (snd (X ⊗ X₂) A ≫ N.ev A P)) =
        N.comp (fst X A ▷ (X₁ ⊕ₒ X₂) ≫ Distributive.case q₁ q₂)
          (fst (X ⊗ A) (X₁ ⊕ₒ X₂) ≫ snd X A ≫ N.ev A P) := by
      apply Distributive.case_ext <;>
        simp [N.reidx_comp, lift_fst_comp_snd, whisker_exchange_assoc]
    rw [e] at key
    simpa [N.reidx_comp] using key
  | _, .with_ c d, X, X₁, X₂, q₁, q₂, h₁, h₂ => by
    simp only [pred] at h₁ h₂ ⊢
    rw [← N.proof_case_comp_unit, ← N.proof_case_comp_unit]
    exact ⟨proof_pred_case c h₁.1 h₂.1, proof_pred_case d h₁.2 h₂.2⟩
  | _, .triv _, _, _, _, _, _, _, _ => trivial

theorem proof_pred_lift_case {P : N.Obj} (c : Code N P) {X X₁ X₂ : V} (s : X ⟶ X₁ ⊕ₒ X₂)
    {q₁ : X ⊗ X₁ ⟶ N.hom N.I P} {q₂ : X ⊗ X₂ ⟶ N.hom N.I P} (h₁ : c.pred (X ⊗ X₁) q₁)
    (h₂ : c.pred (X ⊗ X₂) q₂) : c.pred X (lift (𝟙 X) s ≫ Distributive.case q₁ q₂) :=
  proof_pred_reidx c _ (proof_pred_case c h₁ h₂)

end Code

variable {N : Model V}

namespace Pres

variable {P Q R : N.Obj} {c : Code N P} {d : Code N Q} {e : Code N R} {Γ : V}

theorem proof_comp {f : Γ ⟶ N.hom P Q} {g : Γ ⟶ N.hom Q R} (hf : Pres c d f) (hg : Pres d e g) :
    Pres c e (N.comp f g) := by
  constructor
  intro X σ p hp
  rw [N.reidx_comp, ← N.assoc]
  exact hg.app σ _ (hf.app σ p hp)

theorem proof_reidx {Γ' : V} (u : Γ' ⟶ Γ) {f : Γ ⟶ N.hom P Q} (hf : Pres c d f) :
    Pres c d (u ≫ f) := by
  constructor
  intro X σ p hp
  rw [← Category.assoc]
  exact hf.app (σ ≫ u) p hp

theorem proof_lift_case {A B : V} (s : Γ ⟶ A ⊕ₒ B) {f₁ : Γ ⊗ A ⟶ N.hom P Q}
    {f₂ : Γ ⊗ B ⟶ N.hom P Q} (h₁ : Pres c d f₁) (h₂ : Pres c d f₂) :
    Pres c d (lift (𝟙 Γ) s ≫ Distributive.case f₁ f₂) := by
  constructor
  intro X σ p hp
  have e : N.comp p (σ ≫ lift (𝟙 Γ) s ≫ Distributive.case f₁ f₂) =
      lift (𝟙 X) (σ ≫ s) ≫ Distributive.case (N.comp (fst X A ≫ p) (σ ▷ A ≫ f₁))
        (N.comp (fst X B ≫ p) (σ ▷ B ≫ f₂)) := by
    rw [N.comp_case, N.reidx_comp, ← Distributive.whiskerRight_case]
    simp
  rw [e]
  exact Code.proof_pred_lift_case d _ (h₁.app _ _ (Code.proof_pred_reidx c _ hp))
    (h₂.app _ _ (Code.proof_pred_reidx c _ hp))

theorem proof_cocur {A : V} {u : Γ ⊗ A ⟶ N.hom P Q} (hu : Pres c d u) :
    Pres (.tensor A c) d (N.cocur u) := by
  constructor
  intro X σ q hq
  obtain ⟨a, p', hp', rfl⟩ := hq
  rw [N.assoc, N.comp_inn_cocur]
  exact hu.app _ p' hp'

theorem proof_cur {A : V} {t : Γ ⊗ A ⟶ N.hom P Q} (ht : Pres c d t) : Pres c (.arr A d) (N.cur t) := by
  constructor
  intro X σ p hp
  show d.pred (X ⊗ A) _
  rw [N.reidx_comp, N.assoc, N.reidx_cur, N.cur_ev]
  exact ht.app _ _ (Code.proof_pred_reidx c _ hp)

theorem proof_ev {A : V} (a : Γ ⟶ A) : Pres (.arr A c) c (a ≫ N.ev A P) := by
  constructor
  intro X σ q hq
  have h := Code.proof_pred_reidx c (lift (𝟙 X) (σ ≫ a)) hq
  simpa [N.reidx_comp] using h

theorem proof_pair {f : Γ ⟶ N.hom P Q} {g : Γ ⟶ N.hom P R} (hf : Pres c d f) (hg : Pres c e g) :
    Pres c (.with_ d e) (N.pair f g) := by
  constructor
  intro X σ p hp
  refine ⟨?_, ?_⟩
  · rw [N.reidx_pair, N.comp_pair, N.pair_fst]
    exact hf.app σ p hp
  · rw [N.reidx_pair, N.comp_pair, N.pair_snd]
    exact hg.app σ p hp

theorem proof_cinl (c : Code N P) (d : Code N Q) (Γ : V) :
    Pres c (.oplus c d) (toUnit Γ ≫ N.cinl P Q) := by
  constructor
  intro X σ q hq
  refine ⟨𝟙_ V, 𝟘_ V, toUnit X ≫ Distributive.inl _ _, fst _ _ ≫ q, Distributive.abort,
    Code.proof_pred_reidx c _ hq, Code.proof_pred_of_zero d (snd _ _) _, ?_⟩
  simp [N.reidx_comp]

theorem proof_cinr (c : Code N P) (d : Code N Q) (Γ : V) :
    Pres d (.oplus c d) (toUnit Γ ≫ N.cinr P Q) := by
  constructor
  intro X σ q hq
  refine ⟨𝟘_ V, 𝟙_ V, toUnit X ≫ Distributive.inr _ _, Distributive.abort, fst _ _ ≫ q,
    Code.proof_pred_of_zero c (snd _ _) _, Code.proof_pred_reidx d _ hq, ?_⟩
  simp [N.reidx_comp]

theorem proof_copair {f : Γ ⟶ N.hom P R} {g : Γ ⟶ N.hom Q R} (hf : Pres c e f) (hg : Pres d e g) :
    Pres (.oplus c d) e (N.copair f g) := by
  constructor
  intro X σ q hq
  obtain ⟨X₁, X₂, s, p₁, p₂, hp₁, hp₂, rfl⟩ := hq
  have e₁ : N.comp p₁ ((fst X X₁ ≫ σ) ≫ f) =
      N.comp (N.comp p₁ (toUnit _ ≫ N.cinl P Q)) (fst X X₁ ≫ σ ≫ N.copair f g) := by
    rw [N.assoc, N.reidx_copair, N.reidx_copair, N.inl_copair, Category.assoc]
  have e₂ : N.comp p₂ ((fst X X₂ ≫ σ) ≫ g) =
      N.comp (N.comp p₂ (toUnit _ ≫ N.cinr P Q)) (fst X X₂ ≫ σ ≫ N.copair f g) := by
    rw [N.assoc, N.reidx_copair, N.reidx_copair, N.inr_copair, Category.assoc]
  have key := Code.proof_pred_lift_case e s (hf.app (fst X X₁ ≫ σ) p₁ hp₁)
    (hg.app (fst X X₂ ≫ σ) p₂ hp₂)
  rw [e₁, e₂, N.case_comp] at key
  simpa [N.reidx_comp] using key

theorem proof_init (d : Code N Q) (f : Γ ⟶ N.hom N.empty Q) : Pres .empty d f := by
  constructor
  intro X σ q hq
  obtain ⟨z⟩ := hq
  exact Code.proof_pred_of_zero d z _

end Pres

theorem Copow.Good.proof_free (N : Model V) (A : V) :
    (Copow.free N N.I A).Good (.tensor A .one) where
  gen {Y} w := ⟨w, toUnit Y ≫ N.id N.I, rfl, (N.id_comp _).symm⟩
  char p hp := by
    obtain ⟨a, p', hp', rfl⟩ := hp
    simp only [Code.pred] at hp'
    exact ⟨a, by rw [hp', N.id_comp]; rfl⟩

theorem Copow.Good.proof_sum {A₁ A₂ : V} {X₁ X₂ : N.Obj} {c₁ : Copow N N.I A₁ X₁}
    {c₂ : Copow N N.I A₂ X₂} {k₁ : Code N X₁} {k₂ : Code N X₂} (h₁ : c₁.Good k₁)
    (h₂ : c₂.Good k₂) : (c₁.sum c₂).Good (.oplus k₁ k₂) where
  gen {Y} w := by
    refine ⟨A₁, A₂, w, snd _ _ ≫ c₁.inn, snd _ _ ≫ c₂.inn, h₁.gen _, h₂.gen _, ?_⟩
    rw [N.proof_reidx_comp_unit, N.proof_reidx_comp_unit, Distributive.proof_lift_case_snd]
    rfl
  char p hp := by
    obtain ⟨Y₁, Y₂, s, p₁, p₂, hp₁, hp₂, rfl⟩ := hp
    obtain ⟨w₁, rfl⟩ := h₁.char p₁ hp₁
    obtain ⟨w₂, rfl⟩ := h₂.char p₂ hp₂
    refine ⟨lift (𝟙 _) s ≫ Distributive.case (w₁ ≫ Distributive.inl _ _)
      (w₂ ≫ Distributive.inr _ _), ?_⟩
    rw [Category.assoc, Distributive.case_comp, Category.assoc, Category.assoc,
      Copow.inl_sum_inn, Copow.inr_sum_inn, N.proof_reidx_comp_unit, N.proof_reidx_comp_unit]

theorem Copow.Good.proof_zero (N : Model V) : (Copow.zero N N.I).Good .empty where
  gen w := ⟨w⟩
  char p hp := by
    obtain ⟨z⟩ := hp
    exact ⟨z, Distributive.hom_ext_of_zero z _ _⟩

theorem proof_toK_pure_of_pres {A B : V} {X Y : N.Obj} {cX : Copow N N.I A X} {cY : Copow N N.I B Y}
    {kX : Code N X} {kY : Code N Y} (hX : cX.Good kX) (hY : cY.Good kY) {Γ : V}
    {f : Γ ⟶ N.hom X Y} (hf : Pres kX kY f) : ∃ w : Γ ⊗ A ⟶ B, toK cX cY f = N.Kd.pure w := by
  obtain ⟨w, hw⟩ := hY.char _ (hf.app (fst Γ A) _ (hX.gen (snd Γ A)))
  refine ⟨w, ?_⟩
  show _ = w ≫ N.inn B N.I
  rw [toK, N.reidx_comp, ← N.assoc, hw, cY.reidx_phi, Copow.phi]
  simpa using cY.comp_inn_cocur (𝟙 _) w (snd (Γ ⊗ A) B ≫ N.inn B N.I)

end Model

end SSA
