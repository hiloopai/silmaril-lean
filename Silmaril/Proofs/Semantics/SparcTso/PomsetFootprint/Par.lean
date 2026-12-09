module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Cut

/-!
# Proofs: decomposition along a parallel split (Prop. 3.8)

For a proper parallel split `T` of `P↾S`, every footstep of `P↾S` under `Λ` is
`(σ₁ ∪ σ₂, τ₁ ∪ τ₂)` for footsteps of `P↾T` and `P↾(S∧¬T)` under the projections
of `Λ`. A derivation may split `P↾S` along another `T'`; the four blocks
`T∧T'`, `T∧¬T'`, `¬T∧T'`, `¬T∧¬T'` (some possibly empty) are regrouped.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}

/-! ## Unions of consistent states -/

theorem compat_union_left' {σ₁ σ₂ τ : BState Loc Val} (h₁₂ : Compat σ₁ σ₂)
    (h : Compat (union σ₁ σ₂) τ) : Compat σ₁ τ ∧ Compat σ₂ τ := by
  refine ⟨fun l a b ha hb => h l a b (by simp [BState.union, ha]) hb, fun l a b ha hb => ?_⟩
  cases h₁ : σ₁ l with
  | none => exact h l a b (by simp [BState.union, h₁, ha]) hb
  | some c =>
    have := h₁₂ l c a h₁ ha
    subst this
    exact h l c b (by simp [BState.union, h₁]) hb

theorem compat_union_right' {σ τ₁ τ₂ : BState Loc Val} (h₁₂ : Compat τ₁ τ₂)
    (h : Compat σ (union τ₁ τ₂)) : Compat σ τ₁ ∧ Compat σ τ₂ := by
  have := compat_union_left' h₁₂ (fun l a b ha hb => (h l b a hb ha).symm)
  exact ⟨fun l a b ha hb => (this.1 l b a hb ha).symm, fun l a b ha hb => (this.2 l b a hb ha).symm⟩

theorem compat_union_of {σ τ₁ τ₂ : BState Loc Val} (h₁ : Compat σ τ₁) (h₂ : Compat σ τ₂) :
    Compat σ (union τ₁ τ₂) := by
  intro l a b ha hb
  cases h : τ₁ l with
  | none => exact h₂ l a b ha (by simpa [BState.union, h] using hb)
  | some c => exact h₁ l a b ha (by simpa [BState.union, h] using hb)

theorem compat_union_of_left {σ₁ σ₂ τ : BState Loc Val} (h₁ : Compat σ₁ τ) (h₂ : Compat σ₂ τ) :
    Compat (union σ₁ σ₂) τ := by
  have := compat_union_of (fun l a b ha hb => (h₁ l b a hb ha).symm)
    (fun l a b ha hb => (h₂ l b a hb ha).symm)
  exact fun l a b ha hb => (this l b a hb ha).symm

theorem zeta_union' {σ τ : BState Loc Val} (hσ : Zeta σ) (hτ : Zeta τ) : Zeta (union σ τ) := by
  intro x e h
  cases hs : σ (.buf x) with
  | some a => exact hσ x e (by simpa [BState.union, hs] using h)
  | none => exact hτ x e (by simpa [BState.union, hs] using h)

/-- `(a ∪ b) ∪ (c ∪ d) = (a ∪ c) ∪ (b ∪ d)` when `b ⇑ c`. -/
theorem union_swap (a b c d : BState Loc Val) (hbc : Compat b c) :
    union (union a b) (union c d) = union (union a c) (union b d) := by
  funext l
  simp only [BState.union]
  cases ha : a l <;> cases hb : b l <;> cases hc : c l <;> simp
  exact hbc l _ _ hb hc

theorem union_empty' (σ : BState Loc Val) : union σ empty = σ := by
  funext l; simp only [BState.union, BState.empty]; cases σ l <;> rfl

theorem empty_union' (σ : BState Loc Val) : union empty σ = σ := rfl

/-! ## Projections -/

theorem relProj_comp {P : Pomset.{u} (Act Loc Val)} (A B : P.E → Prop) (hAB : ∀ a, A a → B a)
    (Λ : List (Slot P)) :
    (Λ.filterMap (Slot.relProj B)).filterMap (Slot.relProj A) = Λ.filterMap (Slot.relProj A) := by
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with e | w
  · by_cases hB : B e
    · simp [Slot.relProj, hB]
    · have hA : ¬ A e := fun h => hB (hAB e h)
      simp only [Slot.relProj, hB, hA, ite_false]
      cases P.label e <;> rfl
  · rfl

theorem relProj_self {P : Pomset.{u} (Act Loc Val)} (A : P.E → Prop) {Λ : List (Slot P)}
    (h : ∀ a, .inl a ∈ Λ → A a) : Λ.filterMap (Slot.relProj A) = Λ := by
  induction Λ with
  | nil => rfl
  | cons x Λ ih =>
    rw [List.filterMap_cons, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rcases x with e | w
    · simp [Slot.relProj, h e (by simp)]
    · rfl

theorem relProj_congr {P : Pomset.{u} (Act Loc Val)} {A B : P.E → Prop} (h : ∀ a, A a ↔ B a)
    (Λ : List (Slot P)) : Λ.filterMap (Slot.relProj A) = Λ.filterMap (Slot.relProj B) := by
  have : A = B := funext fun a => propext (h a)
  rw [this]

theorem relProj_sub {P : Pomset.{u} (Act Loc Val)} (A : P.E → Prop) (Λ : List (Slot P)) :
    ∀ a, .inl a ∈ Λ.filterMap (Slot.relProj A) → A a := by
  intro a ha
  obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 ha
  rcases x with e | w
  · by_cases hA : A e
    · simp [Slot.relProj, hA] at hx; rw [← hx]; exact hA
    · simp only [Slot.relProj, hA, ite_false] at hx
      split at hx <;> simp at hx
  · simp [Slot.relProj] at hx

variable [DecidableEq Loc]

/-! ## Pieces: footsteps of possibly empty sub-pomsets -/

/-- A footstep of `P↾Q` under `Λ↾Q` with empty buffers, or the unit when `Q` is empty. -/
def Piece (P : Pomset.{u} (Act Loc Val)) (Q : P.E → Prop) (Λ : List (Slot P))
    (x : Footstep Loc Val) : Prop :=
  (FPR P Q (Λ.filterMap (Slot.relProj Q)) x ∧ Zeta x.1 ∧ Zeta x.2) ∨
    ((∀ z, ¬ Q z) ∧ x = (BState.empty, BState.empty))

theorem piece_zeta {P : Pomset.{u} (Act Loc Val)} {Q : P.E → Prop} {Λ : List (Slot P)}
    {x : Footstep Loc Val} (h : Piece P Q Λ x) : Zeta x.1 ∧ Zeta x.2 := by
  rcases h with ⟨-, z, z'⟩ | ⟨-, rfl⟩
  · exact ⟨z, z'⟩
  · exact ⟨fun _ _ h => by simp [BState.empty] at h, fun _ _ h => by simp [BState.empty] at h⟩

theorem piece_congr {P : Pomset.{u} (Act Loc Val)} {Q Q' : P.E → Prop} (hQ : ∀ a, Q a ↔ Q' a)
    {Λ : List (Slot P)} {x : Footstep Loc Val} (h : Piece P Q Λ x) : Piece P Q' Λ x := by
  have : Q = Q' := funext fun a => propext (hQ a)
  subst this; exact h

/-- Projecting further: a piece for `Q` under `Λ↾R` with `Q ⊆ R` is a piece under `Λ`. -/
theorem piece_proj {P : Pomset.{u} (Act Loc Val)} {Q R : P.E → Prop} (hQR : ∀ a, Q a → R a)
    {Λ : List (Slot P)} {x : Footstep Loc Val} (h : Piece P Q (Λ.filterMap (Slot.relProj R)) x) :
    Piece P Q Λ x := by
  unfold Piece at h ⊢
  rwa [relProj_comp Q R hQR] at h

/-- Two pieces for complementary parts of a parallel split of `Q` combine. -/
theorem piece_union {P : Pomset.{u} (Act Loc Val)} {Q Q₁ : P.E → Prop}
    (hQ₁ : ∀ a, Q₁ a → Q a)
    (hsplit : ∀ a b, Q₁ a → Q b → ¬ Q₁ b → ¬ P.lt a b ∧ ¬ P.lt b a)
    {Λ : List (Slot P)} {x₁ x₂ : Footstep Loc Val}
    (h₁ : Piece P Q₁ Λ x₁) (h₂ : Piece P (fun a => Q a ∧ ¬ Q₁ a) Λ x₂)
    (c : Compat x₁.1 x₂.1) (c' : Compat x₁.2 x₂.2) :
    Piece P Q Λ (union x₁.1 x₂.1, union x₁.2 x₂.2) := by
  rcases h₁ with ⟨f₁, z₁, z₁'⟩ | ⟨e₁, rfl⟩ <;> rcases h₂ with ⟨f₂, z₂, z₂'⟩ | ⟨e₂, rfl⟩
  · left
    refine ⟨FPR.par Q Q₁ hQ₁ hsplit _ (relProj_sub Q Λ) x₁ x₂ ?_ ?_ z₁ z₁' z₂ z₂' c c',
      zeta_union' z₁ z₂, zeta_union' z₁' z₂'⟩
    · rwa [relProj_comp Q₁ Q hQ₁]
    · rwa [relProj_comp _ Q fun a h => h.1]
  · have hQ : ∀ a, Q₁ a ↔ Q a := fun a => ⟨hQ₁ a, fun h => by
      by_contra hn; exact e₂ a ⟨h, hn⟩⟩
    have := piece_congr hQ (Or.inl ⟨f₁, z₁, z₁'⟩ : Piece P Q₁ Λ x₁)
    simpa [union_empty'] using this
  · have hQ : ∀ a, (Q a ∧ ¬ Q₁ a) ↔ Q a := fun a => ⟨fun h => h.1, fun h => ⟨h, e₁ a⟩⟩
    have := piece_congr hQ (Or.inl ⟨f₂, z₂, z₂'⟩ : Piece P _ Λ x₂)
    simpa [empty_union'] using this
  · right
    refine ⟨fun a ha => ?_, by simp [union_empty']⟩
    by_cases h : Q₁ a
    · exact e₁ a h
    · exact e₂ a ⟨ha, h⟩

/-- The conclusion of Prop. 3.8 for a split `T` of `P↾S`. -/
def ParSplits (P : Pomset.{u} (Act Loc Val)) (S T : P.E → Prop) (Λ : List (Slot P))
    (s : Footstep Loc Val) : Prop :=
  ∃ t₁ t₂ : Footstep Loc Val, FPR P T (Λ.filterMap (Slot.relProj T)) t₁ ∧
    FPR P (fun a => S a ∧ ¬ T a) (Λ.filterMap (Slot.relProj fun a => S a ∧ ¬ T a)) t₂ ∧
    Zeta t₁.1 ∧ Zeta t₁.2 ∧ Zeta t₂.1 ∧ Zeta t₂.2 ∧ Compat t₁.1 t₂.1 ∧ Compat t₁.2 t₂.2 ∧
    s = (union t₁.1 t₂.1, union t₁.2 t₂.2)

theorem piece_split {P : Pomset.{u} (Act Loc Val)} {X : P.E → Prop} {Λ : List (Slot P)}
    {x : Footstep Loc Val} (hx : FPR P X Λ x) (zx : Zeta x.1) (zx' : Zeta x.2)
    (ih : ∀ T : P.E → Prop, (∀ a, T a → X a) →
      (∀ a b, T a → X b → ¬ T b → ¬ P.lt a b ∧ ¬ P.lt b a) → (∃ a, T a) →
      (∃ b, X b ∧ ¬ T b) → ParSplits P X T Λ x)
    (Y : P.E → Prop) (hY : ∀ a b, X a → Y a → X b → ¬ Y b → ¬ P.lt a b ∧ ¬ P.lt b a) :
    ∃ a b : Footstep Loc Val, Piece P (fun z => X z ∧ Y z) Λ a ∧
      Piece P (fun z => X z ∧ ¬ Y z) Λ b ∧ Compat a.1 b.1 ∧ Compat a.2 b.2 ∧
      x = (union a.1 b.1, union a.2 b.2) := by
  by_cases hA : ∃ z, X z ∧ Y z
  · by_cases hB : ∃ z, X z ∧ ¬ Y z
    · obtain ⟨t₁, t₂, f₁, f₂, z₁, z₁', z₂, z₂', c, c', rfl⟩ := ih (fun z => X z ∧ Y z)
        (fun _ h => h.1) (fun a b ha hb hnb => hY a b ha.1 ha.2 hb fun h => hnb ⟨hb, h⟩) hA
        (by obtain ⟨z, hz, hnz⟩ := hB; exact ⟨z, hz, fun h => hnz h.2⟩)
      have hc : ∀ a, (X a ∧ ¬ (X a ∧ Y a)) ↔ (X a ∧ ¬ Y a) :=
        fun a => ⟨fun h => ⟨h.1, fun hy => h.2 ⟨h.1, hy⟩⟩, fun h => ⟨h.1, fun hy => h.2 hy.2⟩⟩
      refine ⟨t₁, t₂, Or.inl ⟨f₁, z₁, z₁'⟩, Or.inl ⟨?_, z₂, z₂'⟩, c, c', rfl⟩
      rw [← relProj_congr hc]
      exact fpr_congr hc f₂
    · have hc : ∀ a, X a ↔ (X a ∧ Y a) := fun a => ⟨fun h => ⟨h, by
        by_contra hn; exact hB ⟨a, h, hn⟩⟩, fun h => h.1⟩
      refine ⟨x, (empty, empty), Or.inl ⟨?_, zx, zx'⟩,
        Or.inr ⟨fun z hz => hB ⟨z, hz⟩, rfl⟩, fun _ _ _ _ h => by simp [BState.empty] at h,
        fun _ _ _ _ h => by simp [BState.empty] at h, by simp [union_empty']⟩
      rw [← relProj_congr hc, relProj_self X (fpr_sub hx)]
      exact fpr_congr hc hx
  · by_cases hB : ∃ z, X z ∧ ¬ Y z
    · have hc : ∀ a, X a ↔ (X a ∧ ¬ Y a) := fun a => ⟨fun h => ⟨h, fun hy => hA ⟨a, h, hy⟩⟩,
        fun h => h.1⟩
      refine ⟨(empty, empty), x, Or.inr ⟨fun z hz => hA ⟨z, hz⟩, rfl⟩, Or.inl ⟨?_, zx, zx'⟩,
        fun _ _ _ h => by simp [BState.empty] at h,
        fun _ _ _ h => by simp [BState.empty] at h, by simp [empty_union']⟩
      rw [← relProj_congr hc, relProj_self X (fpr_sub hx)]
      exact fpr_congr hc hx
    · obtain ⟨z, hz⟩ := fpr_nonempty hx
      by_cases hy : Y z
      · exact absurd ⟨z, hz, hy⟩ hA
      · exact absurd ⟨z, hz, hy⟩ hB

theorem piece_fpr {P : Pomset.{u} (Act Loc Val)} {Q : P.E → Prop} {Λ : List (Slot P)}
    {x : Footstep Loc Val} (h : Piece P Q Λ x) (hQ : ∃ a, Q a) :
    FPR P Q (Λ.filterMap (Slot.relProj Q)) x := by
  rcases h with ⟨f, -, -⟩ | ⟨e, -⟩
  · exact f
  · obtain ⟨a, ha⟩ := hQ; exact absurd ha (e a)

/-- The decomposition lemma behind Prop. 3.8. -/
theorem fpr_par_split {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) :
    ∀ T : P.E → Prop, (∀ a, T a → S a) →
      (∀ a b, T a → S b → ¬ T b → ¬ P.lt a b ∧ ¬ P.lt b a) → (∃ a, T a) →
      (∃ b, S b ∧ ¬ T b) → ParSplits P S T Λ s := by
  induction h with
  | act S e hS he L₁ L₂ s hs =>
    intro T hTS _ ⟨a, ha⟩ ⟨b, hb, hTb⟩
    exact (hTb (by rw [he b hb, ← he a (hTS a ha)]; exact ha)).elim
  | seq S T' hT'S hcut' Λ₁ Λ₂ t₁ t₂ h₁ h₂ ok =>
    intro T hTS hsplit ⟨a, ha⟩ ⟨b, hb, hTb⟩
    obtain ⟨c, hc⟩ := fpr_nonempty h₁
    obtain ⟨d, hd, hT'd⟩ := fpr_nonempty h₂
    exfalso
    by_cases hTc : T c <;> by_cases hTd : T d
    · by_cases hT'b : T' b
      · exact (hsplit d b hTd hb hTb).2 (hcut' b d hT'b hd hT'd)
      · exact (hsplit c b hTc hb hTb).1 (hcut' c b hc hb hT'b)
    · exact (hsplit c d hTc hd hTd).1 (hcut' c d hc hd hT'd)
    · exact (hsplit d c hTd (hT'S c hc) hTc).2 (hcut' c d hc hd hT'd)
    · by_cases hT'a : T' a
      · exact (hsplit a d ha hd hTd).1 (hcut' a d hT'a hd hT'd)
      · exact (hsplit a c ha (hT'S c hc) hTc).2 (hcut' c a hc (hTS a ha) hT'a)
  | par S T' hT'S hsplit' Λ hΛ t₁ t₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro T hTS hsplit hT hnT
    obtain ⟨a₁, b₁, pa₁, pb₁, cab₁, cab₁', rfl⟩ := piece_split h₁ z₁ z₁' ih₁ T
      (fun x y _ hx _ hny => hsplit x y hx (hT'S y ‹_›) hny)
    obtain ⟨a₂, b₂, pa₂, pb₂, cab₂, cab₂', rfl⟩ := piece_split h₂ z₂ z₂' ih₂ T
      (fun x y _ hx hy hny => hsplit x y hx hy.1 hny)
    have pa₁ := piece_proj (fun _ h => h.1) pa₁
    have pb₁ := piece_proj (fun _ h => h.1) pb₁
    have pa₂ := piece_proj (fun _ h => h.1) pa₂
    have pb₂ := piece_proj (fun _ h => h.1) pb₂
    obtain ⟨ca₁a₂, cb₁a₂⟩ := compat_union_left' cab₁ (compat_union_right' cab₂ c).1
    obtain ⟨ca₁b₂, cb₁b₂⟩ := compat_union_left' cab₁ (compat_union_right' cab₂ c).2
    obtain ⟨ca₁a₂', cb₁a₂'⟩ := compat_union_left' cab₁' (compat_union_right' cab₂' c').1
    obtain ⟨ca₁b₂', cb₁b₂'⟩ := compat_union_left' cab₁' (compat_union_right' cab₂' c').2
    have u₁ : Piece P T Λ (union a₁.1 a₂.1, union a₁.2 a₂.2) :=
      piece_union (Q₁ := fun z => T' z ∧ T z) (fun _ h => h.2)
        (fun x y hx hy hny => hsplit' x y hx.1 (hTS y hy) fun h => hny ⟨h, hy⟩)
        pa₁ (piece_congr (fun z => ⟨fun h => ⟨h.2, fun h' => h.1.2 h'.1⟩,
          fun h => ⟨⟨hTS z h.1, fun h' => h.2 ⟨h', h.1⟩⟩, h.1⟩⟩) pa₂) ca₁a₂ ca₁a₂'
    have u₂ : Piece P (fun z => S z ∧ ¬ T z) Λ (union b₁.1 b₂.1, union b₁.2 b₂.2) :=
      piece_union (Q₁ := fun z => T' z ∧ ¬ T z) (fun z h => ⟨hT'S z h.1, h.2⟩)
        (fun x y hx hy hny => hsplit' x y hx.1 hy.1 fun h => hny ⟨h, hy.2⟩)
        pb₁ (piece_congr (fun z => ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun h' => h.1.2 h'.1⟩,
          fun h => ⟨⟨h.1.1, fun h' => h.2 ⟨h', h.1.2⟩⟩, h.1.2⟩⟩) pb₂) cb₁b₂ cb₁b₂'
    obtain ⟨zu₁, zu₁'⟩ := piece_zeta u₁
    obtain ⟨zu₂, zu₂'⟩ := piece_zeta u₂
    refine ⟨_, _, piece_fpr u₁ hT, piece_fpr u₂ hnT, zu₁, zu₁', zu₂, zu₂',
      compat_union_of_left (compat_union_of cab₁ ca₁b₂) (compat_union_of ?_ cab₂),
      compat_union_of_left (compat_union_of cab₁' ca₁b₂') (compat_union_of ?_ cab₂'), ?_⟩
    · exact fun l x y hx hy => (cb₁a₂ l y x hy hx).symm
    · exact fun l x y hx hy => (cb₁a₂' l y x hy hx).symm
    · simp only
      rw [union_swap _ _ _ _ cb₁a₂, union_swap _ _ _ _ cb₁a₂']

omit [DecidableEq Loc] in
theorem parProj_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) (Λ : List (Slot P)) :
    (Λ.filterMap (Slot.parProj D)).map (Slot.lift D) = Λ.filterMap (Slot.relProj D) := by
  rw [List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with a | w
  · by_cases h : D a
    · simp [Slot.parProj, Slot.relProj, h, Slot.lift]
    · simp only [Slot.parProj, Slot.relProj, h, dite_false, ite_false]
      cases P.label a <;> rfl
  · rfl

/-- Prop. 3.8 along a proper parallel split `D`:
`⟦P⟧_Λ = ⟦P↾D⟧_{Λ₁} ∥ ⟦P↾¬D⟧_{Λ₂}` with the `Par` projections `Λᵢ` of `Λ`. -/
theorem par_eq (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop) (hD : IsParSplit P D)
    (hp : Proper P D) (Λ : List (Slot P)) :
    pomsetFp P Λ = parFp (pomsetFp (P.induced D) (Λ.filterMap (Slot.parProj D)))
      (pomsetFp (P.induced fun e => ¬ D e) (Λ.filterMap (Slot.parProj fun e => ¬ D e))) := by
  ext s
  constructor
  · intro h
    have h' := (fp_iff_fpr_top Λ s).1 h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
    obtain ⟨t₁, t₂, f₁, f₂, z₁, z₁', z₂, z₂', c, c', rfl⟩ := fpr_par_split h' D
      (fun _ _ => trivial) (fun x y hx _ hy => hD x y hx hy) ⟨a, ha⟩ ⟨b, trivial, hb⟩
    have hc : ∀ x, (True ∧ ¬ D x) ↔ ¬ D x := fun x => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    refine ⟨t₁, ?_, t₂, ?_, z₁, z₁', z₂, z₂', c, c', rfl⟩
    · change FP _ _ t₁
      rw [fp_iff_fpr, parProj_lift]; exact f₁
    · change FP _ _ t₂
      rw [fp_iff_fpr, parProj_lift, ← relProj_congr hc]; exact fpr_congr hc f₂
  · rintro ⟨t₁, h₁, t₂, h₂, z₁, z₁', z₂, z₂', c, c', rfl⟩
    exact FP.par P D hD Λ t₁ t₂ h₁ h₂ z₁ z₁' z₂ z₂' c c'

omit [DecidableEq Loc] in
theorem parProj_inl_pos {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) (a : P.E) (h : D a) :
    Slot.parProj D (.inl a) = some (.inl ⟨a, h⟩) := by
  simp [Slot.parProj, h]

omit [DecidableEq Loc] in
theorem parProj_inl_neg {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) (a : P.E) (h : ¬ D a) :
    Slot.parProj D (.inl a) = match P.label a with
      | .write x v => some (.inr (x, v))
      | _ => none := by
  simp only [Slot.parProj]
  exact dite_eq_right h

omit [DecidableEq Loc] in
theorem parLeftProj_map {P₁ P₂ : Pomset.{u} (Act Loc Val)} (Λ : List (Slot (Pomset.par P₁ P₂))) :
    (Λ.filterMap Slot.parLeftProj).map (Slot.map (parLeft P₁ P₂).symm) =
      Λ.filterMap (Slot.parProj (P := Pomset.par P₁ P₂) fun s => s.isLeft = true) := by
  rw [List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with (a | b) | w
  · refine Eq.trans ?_ (parProj_inl_pos (P := Pomset.par P₁ P₂) (fun s => s.isLeft = true)
      (Sum.inl a) rfl).symm
    exact congrArg (fun z => some (Sum.inl z)) (Subtype.ext (parLeft_symm_apply P₁ P₂ a))
  · refine Eq.trans ?_ (parProj_inl_neg (P := Pomset.par P₁ P₂) (fun s => s.isLeft = true)
      (Sum.inr b) Bool.false_ne_true).symm
    change Option.map _ (match P₂.label b with
      | .write x v => some (Sum.inr (x, v))
      | _ => none) = match P₂.label b with
      | .write x v => some (Sum.inr (x, v))
      | _ => none
    cases P₂.label b <;> rfl
  · rfl

omit [DecidableEq Loc] in
theorem parRightProj_map {P₁ P₂ : Pomset.{u} (Act Loc Val)}
    (Λ : List (Slot (Pomset.par P₁ P₂))) :
    (Λ.filterMap Slot.parRightProj).map (Slot.map (parRight P₁ P₂).symm) =
      Λ.filterMap (Slot.parProj (P := Pomset.par P₁ P₂) fun s => ¬ s.isLeft = true) := by
  rw [List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with (a | b) | w
  · refine Eq.trans ?_ (parProj_inl_neg (P := Pomset.par P₁ P₂)
      (fun s => ¬ s.isLeft = true) (Sum.inl a) (not_not.2 rfl)).symm
    change Option.map _ (match P₁.label a with
      | .write x v => some (Sum.inr (x, v))
      | _ => none) = match P₁.label a with
      | .write x v => some (Sum.inr (x, v))
      | _ => none
    cases P₁.label a <;> rfl
  · refine Eq.trans ?_ (parProj_inl_pos (P := Pomset.par P₁ P₂)
      (fun s => ¬ s.isLeft = true) (Sum.inr b) Bool.false_ne_true).symm
    exact congrArg (fun z => some (Sum.inl z)) (Subtype.ext (parRight_symm_apply P₁ P₂ b))
  · rfl

/-- Prop. 3.8 for `P₁ ∥ P₂` with nonempty components. -/
theorem par_eq_par (P₁ P₂ : Pomset.{u} (Act Loc Val)) [Nonempty P₁.E] [Nonempty P₂.E]
    (Λ : List (Slot (Pomset.par P₁ P₂))) :
    pomsetFp (Pomset.par P₁ P₂) Λ = parFp (pomsetFp P₁ (Λ.filterMap Slot.parLeftProj))
      (pomsetFp P₂ (Λ.filterMap Slot.parRightProj)) := by
  have hp : Proper (Pomset.par P₁ P₂) fun s => s.isLeft = true :=
    ⟨⟨.inl (Classical.arbitrary _), rfl⟩, ⟨.inr (Classical.arbitrary _), Bool.false_ne_true⟩⟩
  rw [par_eq _ _ (isParSplit_par P₁ P₂) hp, ← parLeftProj_map, ← parRightProj_map]
  congr 1
  · ext s; exact fp_iso_iff _ _ s
  · ext s; exact fp_iso_iff _ _ s

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
