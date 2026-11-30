module

public import Silmaril.Semantics.Linking.Relational.Thms
public import Silmaril.Semantics.ModuleTranslation.Link.Defs

@[expose] public section

namespace Silmaril.Proofs.Semantics.ModuleTranslation.Link

open Silmaril.Semantics.Linking.Relational (LinkRel ofWitnesses ofWitnesses_iff)
open Silmaril.Semantics.ModuleTranslation (LinkSpec)
open Silmaril.Semantics.ModuleTranslation.Link

variable {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*}
variable {LA : LinkRel A₁ A₂ A₃} {LB : LinkRel B₁ B₂ B₃}
  {LC : LinkRel C₁ C₂ C₃}
variable {r₁ : SetRel A₁ B₁} {r₂ : SetRel A₂ B₂} {r₃ : SetRel A₃ B₃}
  {s₁ : SetRel B₁ C₁} {s₂ : SetRel B₂ C₂} {s₃ : SetRel B₃ C₃}

theorem paired_comp :
    paired (r₁.comp s₁) (r₂.comp s₂) = (paired r₁ r₂).comp (paired s₁ s₂) := by
  ext ⟨a, c⟩
  constructor
  · rintro ⟨⟨b₁, ar₁, bs₁⟩, ⟨b₂, ar₂, bs₂⟩⟩
    exact ⟨(b₁, b₂), ⟨ar₁, ar₂⟩, ⟨bs₁, bs₂⟩⟩
  · rintro ⟨b, ⟨ar₁, ar₂⟩, ⟨bs₁, bs₂⟩⟩
    exact ⟨⟨b.1, ar₁, bs₁⟩, ⟨b.2, ar₂, bs₂⟩⟩

theorem decomposes_iff :
    Decomposes LA LB r₁ r₂ r₃ ↔
      ∀ ⦃a x y⦄, (a, x) ∈ LA → (x, y) ∈ r₃ →
        ∃ b, (a.1, b.1) ∈ r₁ ∧ (a.2, b.2) ∈ r₂ ∧ (b, y) ∈ LB :=
  ⟨fun h a x y hA hR => by
      obtain ⟨b, hab, hB⟩ := @h (a, y) ⟨x, hA, hR⟩
      exact ⟨b, hab.1, hab.2, hB⟩,
    fun h _ ⟨_, hA, hR⟩ => by
      obtain ⟨b, left, right, hB⟩ := h hA hR
      exact ⟨b, ⟨left, right⟩, hB⟩⟩

theorem decomposes_comp (first : Decomposes LA LB r₁ r₂ r₃)
    (second : Decomposes LB LC s₁ s₂ s₃) :
    Decomposes LA LC (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) := by
  rintro ⟨a, z⟩ ⟨x, hA, y, rxy, syz⟩
  obtain ⟨b, rab, hB⟩ := @first (a, y) ⟨x, hA, rxy⟩
  obtain ⟨c, sbc, hC⟩ := @second (b, z) ⟨y, hB, syz⟩
  exact ⟨c, ⟨⟨b.1, rab.1, sbc.1⟩, ⟨b.2, rab.2, sbc.2⟩⟩, hC⟩

theorem lifts_comp (first : Lifts LA LB r₁ r₂ r₃) (second : Lifts LB LC s₁ s₂ s₃) :
    Lifts LA LC (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) := by
  rintro ⟨a, z⟩ ⟨c, rac, hC⟩
  rw [paired_comp] at rac
  obtain ⟨b, rab, sbc⟩ := rac
  obtain ⟨y, hB, syz⟩ := @second (b, z) ⟨c, sbc, hC⟩
  obtain ⟨x, hA, rxy⟩ := @first (a, y) ⟨b, rab, hB⟩
  exact ⟨x, hA, y, rxy, syz⟩

theorem forth_comp (first : Forth LA LB r₁ r₂ r₃) (second : Forth LB LC s₁ s₂ s₃) :
    Forth LA LC (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) := by
  intro a c x hA rac
  rw [paired_comp] at rac
  obtain ⟨b, rab, sbc⟩ := rac
  obtain ⟨y, hB, rxy⟩ := first hA rab
  obtain ⟨z, hC, syz⟩ := second hB sbc
  exact ⟨z, hC, y, rxy, syz⟩

theorem ofWitnesses_eq_linkSpec_rel {W : Type*} (spec : LinkSpec W A₁ A₂ A₃) :
    ofWitnesses (Witness := fun (_ : A₁) (_ : A₂) => W × A₃)
      (fun l r => {wo | ((l, r), wo.2) ∈ spec wo.1})
      (fun _ _ wo => wo.2) = spec.rel := by
  ext ⟨⟨l, r⟩, out⟩
  rw [ofWitnesses_iff]
  constructor
  · rintro ⟨⟨w, result⟩, h, rfl⟩
    exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact ⟨(w, out), h, rfl⟩

theorem witnessForth_comp {WA WB WC : Type*}
    {source : LinkSpec WA A₁ A₂ A₃} {middle : LinkSpec WB B₁ B₂ B₃}
    {target : LinkSpec WC C₁ C₂ C₃} {r : SetRel WA WB} {s : SetRel WB WC}
    (first : WitnessForth source middle r₁ r₂ r₃ r)
    (second : WitnessForth middle target s₁ s₂ s₃ s) :
    WitnessForth source target (r₁.comp s₁) (r₂.comp s₂) (r₃.comp s₃) (r.comp s) := by
  intro a c x w hA rac
  rw [paired_comp] at rac
  obtain ⟨b, rab, sbc⟩ := rac
  obtain ⟨v, y, rwv, hB, rxy⟩ := first hA rab
  obtain ⟨u, z, svu, hC, syz⟩ := second hB sbc
  exact ⟨u, z, ⟨v, rwv, svu⟩, hC, y, rxy, syz⟩

theorem decomposes_guardInputs {P : Set (A₁ × A₂)} {Q : Set (B₁ × B₂)}
    (h : Decomposes LA LB r₁ r₂ r₃)
    (preserves : ∀ ⦃a b⦄, (a, b) ∈ paired r₁ r₂ → a ∈ P → b ∈ Q) :
    Decomposes (guardInputs P LA) (guardInputs Q LB) r₁ r₂ r₃ := by
  rintro ⟨a, y⟩ ⟨x, ⟨ha, hA⟩, rxy⟩
  obtain ⟨b, rab, hB⟩ := @h (a, y) ⟨x, hA, rxy⟩
  exact ⟨b, rab, preserves rab ha, hB⟩

theorem lifts_guardInputs {P : Set (A₁ × A₂)} {Q : Set (B₁ × B₂)}
    (h : Lifts LA LB r₁ r₂ r₃)
    (reflects : ∀ ⦃a b⦄, (a, b) ∈ paired r₁ r₂ → b ∈ Q → a ∈ P) :
    Lifts (guardInputs P LA) (guardInputs Q LB) r₁ r₂ r₃ := by
  rintro ⟨a, y⟩ ⟨b, rab, ⟨hb, hB⟩⟩
  obtain ⟨x, hA, rxy⟩ := @h (a, y) ⟨b, rab, hB⟩
  exact ⟨x, ⟨reflects rab hb, hA⟩, rxy⟩

end Silmaril.Proofs.Semantics.ModuleTranslation.Link
