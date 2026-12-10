module

public import Silmaril.Logic.Institution.AxiomFamily.Labelled.Comparison

@[expose] public section

/-! # Exact fibres, declaration queries and borrowing of consequence -/

namespace Silmaril.Logic.Institution.AxiomFamily.Labelled

open CategoryTheory

universe m n

variable {Sign : Type} [Category.{0} Sign] (I : Sign ⥤ Room.{0, m, n})
variable {S T : Sign}

theorem label_eq_of_hom {M N : Model I S} (f : M ⟶ N) : label I M = label I N :=
  Discrete.eq_of_hom f.hom.1

@[simp] theorem label_reduct (f : S ⟶ T) (M : Model I T) :
    label I ((reduct I f).obj M) = label I M := rfl

theorem reduct_underlying (f : S ⟶ T) :
    reduct I f ⋙ underlying I S = underlying I T ⋙ (I.map f).mod := rfl

theorem tag_reduct (f : S ⟶ T) (A : AxiomFamily I) :
    tag I T A ⋙ reduct I f = ((institution I A).map f).mod ⋙ tag I S A := rfl

/-- The extension embeds as the full subcategory with label A. -/
def tagFullyFaithful (S : Sign) (A : AxiomFamily I) : (tag I S A).FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom.2
  map_preimage _ := ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) rfl)
  preimage_map _ := rfl

theorem range_tag (A : AxiomFamily I) (M : Model I S) :
    M ∈ Set.range (tag I S A).obj ↔ label I M = A :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨model I (label I M) S M.obj.2 M.property, rfl⟩⟩

theorem sat_tag (A : AxiomFamily I) (M : ((institution I A).obj S).Mod) (φ : (I.obj S).Sen) :
    (room I S).Sat ((tag I S A).obj M) (.inl φ) ↔ ((institution I A).obj S).Sat M φ := Iff.rfl

/-- No ordinary sentence can distinguish two labels of the same interpretation. -/
theorem ordinary_invariant {M N : Model I S} (h : M.obj.2 = N.obj.2) (φ : (I.obj S).Sen) :
    (room I S).Sat M (.inl φ) ↔ (room I S).Sat N (.inl φ) :=
  iff_of_eq (congrArg (fun P => (I.obj S).Sat P φ) h)

/-- Ask about the declaration at T, even when reading the query at another signature S. -/
def declared (S T : Sign) (φ : (I.obj T).Sen) : Sentence I S :=
  .inr (sInf {A : AxiomFamily I | φ ∈ A.obj T})

theorem sat_declared (M : Model I S) (φ : (I.obj T).Sen) :
    (room I S).Sat M (declared I S T φ) ↔ φ ∈ (label I M).obj T :=
  ⟨fun h => h T (fun _ ⟨_, hp, e⟩ => e ▸ hp), fun h => sInf_le h⟩

theorem map_declared (f : S ⟶ T) (U : Sign) (φ : (I.obj U).Sen) :
    (corridor I f).sen (declared I S U φ) = declared I T U φ := rfl

theorem fromBase_modelExpansive : (fromBase I).ModelExpansive :=
  fun _ M => ⟨⟨(Discrete.mk ⊥, M), fun _ h => h.elim⟩, rfl⟩

/-- Every base model can choose the empty label. -/
theorem ordinary_iff (Γ : Set (I.obj S).Sen) (φ : (I.obj S).Sen) :
    (room I S).Entails (Sum.inl '' Γ) (.inl φ) ↔ (I.obj S).Entails Γ φ :=
  ((fromBase I).entails_iff (fromBase_modelExpansive I) S Γ φ).symm

/-- A section on model categories at each total signature. -/
def retag (S : Sign) (A : AxiomFamily I) :
    ((institution I A).obj S).Mod ⥤ (requirement I S A).Models :=
  ObjectProperty.lift _ (tag I S A) (fun _ => (requirement_iff I S A _).mpr (le_refl A))

theorem retag_untag (S : Sign) (A : AxiomFamily I) :
    retag I S A ⋙ untag I S A = 𝟭 _ := rfl

theorem fromTotal_modelExpansive : (fromTotal I).ModelExpansive :=
  fun X M => ⟨(retag I X.fiber X.base).obj M, rfl⟩

/-- An arbitrary set of requirements is equivalent to its join in the raw lattice. -/
theorem queries_iff (M : Model I S) (Q : Set (AxiomFamily I)) :
    M ∈ (room I S).modelsOf (Sum.inr '' Q) ↔ (room I S).Sat M (.inr (sSup Q)) :=
  ⟨fun h => sSup_le (fun B hB => h _ ⟨B, hB, rfl⟩),
   fun h _ ⟨_, hB, e⟩ => e ▸ (le_sSup hB).trans h⟩

/-- Assume a lower bound on declarations and ordinary premises. -/
def premises (A : AxiomFamily I) (Γ : Set (I.obj S).Sen) : Set (Sentence I S) :=
  insert (.inr A) (Sum.inl '' Γ)

theorem models_premises (A : AxiomFamily I) (Γ : Set (I.obj S).Sen) (M : Model I S) :
    M ∈ (room I S).modelsOf (premises I A Γ) ↔
      A ≤ label I M ∧ M.obj.2 ∈ (I.obj S).modelsOf Γ :=
  ⟨fun h => ⟨h _ (.inl rfl), fun φ hφ => h _ (.inr ⟨φ, hφ, rfl⟩)⟩,
   fun ⟨ha, hm⟩ _ hp => hp.elim (fun e => e.symm ▸ ha) (fun ⟨φ, hφ, e⟩ => e ▸ hm φ hφ)⟩

/-- Ordinary conclusions with a lower bound have exactly the fixed dialect's semantics. -/
theorem entails_iff (A : AxiomFamily I) (Γ : Set (I.obj S).Sen) (φ : (I.obj S).Sen) :
    (room I S).Entails (premises I A Γ) (.inl φ) ↔ ((institution I A).obj S).Entails Γ φ :=
  ⟨fun h M hm => h ((tag I S A).obj M) ((models_premises I A Γ _).mpr ⟨le_refl A, hm⟩),
   fun h M hm => let ⟨ha, hg⟩ := (models_premises I A Γ M).mp hm
     h (model I A S M.obj.2 (fun ψ hp => M.property ψ (ha S hp))) hg⟩

/-- With a model, a declaration requirement follows precisely by raw inclusion.
Without a model every conclusion holds vacuously. -/
theorem entails_query_iff (A B : AxiomFamily I) (Γ : Set (I.obj S).Sen)
    (hne : (((institution I A).obj S).modelsOf Γ).Nonempty) :
    (room I S).Entails (premises I A Γ) (.inr B) ↔ B ≤ A :=
  ⟨fun h => hne.elim fun M hm =>
     h ((tag I S A).obj M) ((models_premises I A Γ _).mpr ⟨le_refl A, hm⟩),
   fun h M hm => h.trans ((models_premises I A Γ M).mp hm).1⟩

end Silmaril.Logic.Institution.AxiomFamily.Labelled
