module

public import Silmaril.Semantics.Linking.Relational.Thms
public import Silmaril.Semantics.ModuleTranslation.Link.Defs
public import Silmaril.Semantics.TranslationCeiling.Defs
import Silmaril.Proofs.Semantics.ModuleTranslation.Link.Basic

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.Link

open Silmaril.Semantics.Linking.Relational (LinkRel ofWitnesses)

variable {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*}
variable {LA : LinkRel A₁ A₂ A₃} {LB : LinkRel B₁ B₂ B₃}
  {LC : LinkRel C₁ C₂ C₃}
variable {r₁ t₁ : SetRel A₁ B₁} {r₂ t₂ : SetRel A₂ B₂} {r₃ t₃ : SetRel A₃ B₃}
  {s₁ : SetRel B₁ C₁} {s₂ : SetRel B₂ C₂} {s₃ : SetRel B₃ C₃}

/-- The two intermediate translations determine a single intermediate input pair. -/
theorem paired_comp :
    paired (r₁.comp s₁) (r₂.comp s₂) = (paired r₁ r₂).comp (paired s₁ s₂) :=
  Proofs.Semantics.ModuleTranslation.Link.paired_comp

@[simp] theorem paired_id :
    paired (SetRel.id : SetRel A₁ A₁) (SetRel.id : SetRel A₂ A₂) = SetRel.id := by
  ext ⟨a, b⟩
  exact Prod.ext_iff.symm

theorem paired_mono (left : r₁ ≤ t₁) (right : r₂ ≤ t₂) :
    paired r₁ r₂ ≤ paired t₁ t₂ :=
  fun _ h => ⟨left h.1, right h.2⟩

/-- The decomposition direction with its explicit existential witnesses. -/
theorem decomposes_iff :
    Decomposes LA LB r₁ r₂ r₃ ↔
      ∀ ⦃a x y⦄, (a, x) ∈ LA → (x, y) ∈ r₃ →
        ∃ b, (a.1, b.1) ∈ r₁ ∧ (a.2, b.2) ∈ r₂ ∧ (b, y) ∈ LB :=
  Proofs.Semantics.ModuleTranslation.Link.decomposes_iff

/-- The lifting direction with its explicit existential witness. -/
theorem lifts_iff :
    Lifts LA LB r₁ r₂ r₃ ↔
      ∀ ⦃a b y⦄, (a.1, b.1) ∈ r₁ → (a.2, b.2) ∈ r₂ → (b, y) ∈ LB →
        ∃ x, (a, x) ∈ LA ∧ (x, y) ∈ r₃ :=
  ⟨fun h a b y left right hB => @h (a, y) ⟨b, ⟨left, right⟩, hB⟩,
    fun h _ ⟨_, hab, hB⟩ => h hab.1 hab.2 hB⟩

theorem routes_eq_iff :
    LA.comp r₃ = (paired r₁ r₂).comp LB ↔ Decomposes LA LB r₁ r₂ r₃ ∧ Lifts LA LB r₁ r₂ r₃ :=
  le_antisymm_iff

theorem Decomposes.id (link : LinkRel A₁ A₂ A₃) :
    Decomposes link link SetRel.id SetRel.id SetRel.id := by
  simp [Decomposes]

theorem Lifts.id (link : LinkRel A₁ A₂ A₃) :
    Lifts link link SetRel.id SetRel.id SetRel.id := by
  simp [Lifts]

theorem Forth.id (link : LinkRel A₁ A₂ A₃) :
    Forth link link SetRel.id SetRel.id SetRel.id := by
  rw [Forth, paired_id]
  rintro a _ x ha (rfl : a = _)
  exact ⟨x, ha, rfl⟩

theorem WitnessForth.id {W : Type*} (link : LinkSpec W A₁ A₂ A₃) :
    WitnessForth link link SetRel.id SetRel.id SetRel.id SetRel.id := by
  rw [WitnessForth, paired_id]
  rintro a _ x w ha (rfl : a = _)
  exact ⟨w, x, rfl, ha, rfl⟩

theorem Decomposes.comp (first : Decomposes LA LB r₁ r₂ r₃)
    (second : Decomposes LB LC s₁ s₂ s₃) :
    Decomposes LA LC (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) :=
  Proofs.Semantics.ModuleTranslation.Link.decomposes_comp first second

theorem Lifts.comp (first : Lifts LA LB r₁ r₂ r₃) (second : Lifts LB LC s₁ s₂ s₃) :
    Lifts LA LC (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) :=
  Proofs.Semantics.ModuleTranslation.Link.lifts_comp first second

theorem Forth.comp (first : Forth LA LB r₁ r₂ r₃) (second : Forth LB LC s₁ s₂ s₃) :
    Forth LA LC (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) :=
  Proofs.Semantics.ModuleTranslation.Link.forth_comp first second

/-- Each selected witness is paired with an admitted result, so projection
agrees with `LinkSpec.rel` even when a witness admits several outputs. -/
theorem ofWitnesses_eq_linkSpec_rel {W : Type*} (spec : LinkSpec W A₁ A₂ A₃) :
    ofWitnesses (Witness := fun (_ : A₁) (_ : A₂) => W × A₃)
      (fun l r => {wo | ((l, r), wo.2) ∈ spec wo.1})
      (fun _ _ wo => wo.2) = spec.rel :=
  Proofs.Semantics.ModuleTranslation.Link.ofWitnesses_eq_linkSpec_rel spec

/-- Both local squares use the same intermediate link and its same witness. -/
theorem WitnessForth.comp {WA WB WC : Type*}
    {source : LinkSpec WA A₁ A₂ A₃} {middle : LinkSpec WB B₁ B₂ B₃}
    {target : LinkSpec WC C₁ C₂ C₃} {r : SetRel WA WB} {s : SetRel WB WC}
    (first : WitnessForth source middle r₁ r₂ r₃ r)
    (second : WitnessForth middle target s₁ s₂ s₃ s) :
    WitnessForth source target (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) (r.comp s) :=
  Proofs.Semantics.ModuleTranslation.Link.witnessForth_comp first second

theorem WitnessForth.forth {WA WB : Type*}
    {source : LinkSpec WA A₁ A₂ A₃} {target : LinkSpec WB B₁ B₂ B₃} {r : SetRel WA WB}
    (h : WitnessForth source target r₁ r₂ r₃ r) : Forth source.rel target.rel r₁ r₂ r₃ := by
  rintro a b x ⟨w, hw⟩ pair
  obtain ⟨v, y, _, hv, hy⟩ := h hw pair
  exact ⟨y, ⟨v, hv⟩, hy⟩

variable {LA' : LinkRel A₁ A₂ A₃} {LB' : LinkRel B₁ B₂ B₃}

theorem Decomposes.mono (h : Decomposes LA LB r₁ r₂ r₃) (source : LA' ≤ LA)
    (target : LB ≤ LB') (left : r₁ ≤ t₁) (right : r₂ ≤ t₂) (output : t₃ ≤ r₃) :
    Decomposes LA' LB' t₁ t₂ t₃ :=
  (SetRel.comp_subset_comp source output).trans
    (h.trans (SetRel.comp_subset_comp (paired_mono left right) target))

theorem Lifts.mono (h : Lifts LA LB r₁ r₂ r₃) (source : LA ≤ LA')
    (target : LB' ≤ LB) (left : t₁ ≤ r₁) (right : t₂ ≤ r₂) (output : r₃ ≤ t₃) :
    Lifts LA' LB' t₁ t₂ t₃ :=
  (SetRel.comp_subset_comp (paired_mono left right) target).trans
    (h.trans (SetRel.comp_subset_comp source output))

theorem Forth.mono (h : Forth LA LB r₁ r₂ r₃) (source : LA' ≤ LA)
    (target : LB ≤ LB') (left : t₁ ≤ r₁) (right : t₂ ≤ r₂) (output : r₃ ≤ t₃) :
    Forth LA' LB' t₁ t₂ t₃ := by
  intro a b x hA pair
  obtain ⟨y, hB, hy⟩ := h (source hA) (paired_mono left right pair)
  exact ⟨y, target hB, output hy⟩

theorem WitnessForth.mono {WA WB : Type*}
    {source source' : LinkSpec WA A₁ A₂ A₃} {target target' : LinkSpec WB B₁ B₂ B₃}
    {r t : SetRel WA WB} (h : WitnessForth source target r₁ r₂ r₃ r)
    (hSource : source' ≤ source) (hTarget : target ≤ target') (left : t₁ ≤ r₁)
    (right : t₂ ≤ r₂) (output : r₃ ≤ t₃) (witnesses : r ≤ t) :
    WitnessForth source' target' t₁ t₂ t₃ t := by
  intro a b x w hA pair
  obtain ⟨v, y, hw, hB, hy⟩ := h (hSource w hA) (paired_mono left right pair)
  exact ⟨v, y, witnesses hw, hTarget v hB, output hy⟩

/-- Exact route equality entails equality after closing the outputs. -/
theorem agreesUpTo_of_eq (h : LA.comp r₃ = (paired r₁ r₂).comp LB) (equiv : Setoid B₃) :
    AgreesUpTo LA LB r₁ r₂ r₃ equiv := by
  unfold AgreesUpTo
  rw [h]

/-- Decomposition transports a guard that every admitted input translation preserves. -/
theorem Decomposes.guardInputs {P : Set (A₁ × A₂)} {Q : Set (B₁ × B₂)}
    (h : Decomposes LA LB r₁ r₂ r₃)
    (preserves : ∀ ⦃a b⦄, (a, b) ∈ paired r₁ r₂ → a ∈ P → b ∈ Q) :
    Decomposes (guardInputs P LA) (guardInputs Q LB) r₁ r₂ r₃ :=
  Proofs.Semantics.ModuleTranslation.Link.decomposes_guardInputs h preserves

/-- Lifting transports a guard that every admitted input translation reflects. -/
theorem Lifts.guardInputs {P : Set (A₁ × A₂)} {Q : Set (B₁ × B₂)}
    (h : Lifts LA LB r₁ r₂ r₃)
    (reflects : ∀ ⦃a b⦄, (a, b) ∈ paired r₁ r₂ → b ∈ Q → a ∈ P) :
    Lifts (guardInputs P LA) (guardInputs Q LB) r₁ r₂ r₃ :=
  Proofs.Semantics.ModuleTranslation.Link.lifts_guardInputs h reflects

theorem Forth.guardInputs {P : Set (A₁ × A₂)} {Q : Set (B₁ × B₂)}
    (h : Forth LA LB r₁ r₂ r₃)
    (preserves : ∀ ⦃a b⦄, (a, b) ∈ paired r₁ r₂ → a ∈ P → b ∈ Q) :
    Forth (guardInputs P LA) (guardInputs Q LB) r₁ r₂ r₃ := by
  rintro a b x ⟨ha, hA⟩ pair
  obtain ⟨y, hB, hy⟩ := h hA pair
  exact ⟨y, ⟨preserves pair ha, hB⟩, hy⟩

/-- If the forth proof establishes the semantic profile on linked outputs, a
separate soundness proof puts those outputs under the specified ceiling. -/
theorem Forth.soundOn {profile ceiling : SetRel A₃ B₃}
    (h : Forth LA LB r₁ r₂ (profile ⊓ r₃))
    (sound : TranslationCeiling.SoundOn profile ceiling r₃) : Forth LA LB r₁ r₂ ceiling :=
  h.mono le_rfl le_rfl le_rfl le_rfl sound

end Silmaril.Semantics.ModuleTranslation.Link
