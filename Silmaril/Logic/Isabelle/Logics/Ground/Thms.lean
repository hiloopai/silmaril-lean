module

public import Silmaril.Logic.Isabelle.Logics.Ground.Defs
public import Silmaril.Logic.Institution.Borrowing
import Silmaril.Proofs.Logic.Isabelle.Logics.Ground.Interpretation
import Silmaril.Proofs.Logic.Isabelle.Logics.Ground.Rules

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Ground

open CategoryTheory Institution Silmaril.Consequence
open Institution.Metatheory (HolSig)

universe u

variable {J K : Type} {S T : HolSig} {D : DerivationSystem J} {E : DerivationSystem K}

theorem clause_mem (a : J → Pure.Sentence S) {r ps j} (h : D.Instance r ps j) (k : S ≤ T) :
    Pure.Sentence.map k (clause a ps j) ∈ (rules D a).obj T :=
  ⟨k, r, ps, j, h, rfl⟩

theorem rules_ne_bot (a : J → Pure.Sentence S) {r ps j} (h : D.Instance r ps j) :
    rules D a ≠ ⊥ :=
  fun e => (show clause a ps j ∈ (⊥ : Axioms).obj S from e ▸ clause_mem a h le_rfl)

theorem clause_map (b : K → Pure.Sentence S) (f : J → K) (ps : List J) (j : J) :
    clause b (ps.map f) (f j) = clause (b ∘ f) ps j := by
  induction ps with
  | nil => rfl
  | cons p _ ih => simp only [List.map_cons, clause, ih, Function.comp_apply]

/-- A native rule translation commuting with the encoding gives raw inclusion. -/
theorem rules_le (h : D.Hom E) {a : J → Pure.Sentence S} {b : K → Pure.Sentence S}
    (e : b ∘ h.f = a) : rules D a ≤ rules E b := by
  rintro U φ ⟨k, r, ps, j, hr, he⟩
  exact ⟨k, h.rule r, ps.map h.f, h.f j, h.map_instance r ps j hr,
    by rwa [clause_map, e]⟩

theorem axioms_le (h : D.Hom E) {a : J ↪ ℕ} {b : K ↪ ℕ} (e : ∀ j, b (h.f j) = a j) :
    axioms D a ≤ axioms E b :=
  rules_le h (funext fun j => Subtype.ext (by simp only [Function.comp_apply, sentence, e j]))

/-- Every set of judgments has a pointwise interpretation under every valuation. -/
theorem realizes (code : J ↪ ℕ) (X : Set J) :
    Realizes (interpretationOf.{u} code X) (sentence code) X :=
  Proofs.Logic.Isabelle.Logics.Ground.realizes code X

variable {a : J → Pure.Sentence S} {M : Pure.Model.{u} S}

theorem Realizes.valid_iff {X : Set J} (h : Realizes M a X) (j : J) :
    Pure.Valid M (a j) ↔ j ∈ X :=
  ⟨fun v => (h j (fun _ => HOLLight.Carrier.unit)
    (fun _ A => Classical.choice (A.denote _ _).property) (fun _ => False)).mp (v _ _ _),
    fun hj ρ ν π => (h j ρ ν π).mpr hj⟩

theorem sentence_injective (code : J ↪ ℕ) : Function.Injective (sentence code) := by
  intro p q e
  have h := realizes.{0} code {q}
  exact (h.valid_iff p).mp (e.symm ▸ (h.valid_iff q).mpr rfl)

/-- Instantiation and repeated implication elimination simulate each native step. -/
theorem map_derives {Γ : Set J} {j : J} (h : (nativeER D).Derives Γ j) :
    (logic.{0} (rules D a)).Derives S (a '' Γ) (a j) :=
  Proofs.Logic.Isabelle.Logics.Ground.map_derives h

theorem Realizes.models {X : Syntactic.Theory (nativeER D)} (h : Realizes M a X.sentences) :
    Discrete.mk M ∈ (Pure.room S).modelsOf ((rules D a).obj S) :=
  Proofs.Logic.Isabelle.Logics.Ground.realizes_models h

/-- Decode an arbitrary admitted Pure model by testing validity of each judgment. -/
def reduct (D : DerivationSystem J) (a : J → Pure.Sentence S)
    (N : ((rooms.{u} (rules D a)).obj S).Mod) : Syntactic.Theory (nativeER D) where
  sentences := {j | Pure.Valid N.obj.as (a j)}
  closed _ h := logic_sound.{u} (rules D a) S _ _ (map_derives h) N
    (fun _ ⟨_, hp, eq⟩ => eq ▸ hp)

/-- The judgment translation is a corridor even before proving model expansion. -/
def corridor (D : DerivationSystem J) (a : J → Pure.Sentence S) :
    nativeRoom.{u} D ⟶ (rooms.{u} (rules D a)).obj S where
  sen := a
  mod :=
    { obj N := Discrete.mk (ULift.up (reduct D a N))
      map f := eqToHom (congrArg (fun N => Discrete.mk (ULift.up (reduct D a N)))
        (ObjectProperty.FullSubcategory.ext (congrArg Discrete.mk (Discrete.eq_of_hom f.hom))))
      map_id _ := Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _
      map_comp _ _ := Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _ }
  sat _ _ := Iff.rfl

/-- Select the signature that declares the symbols used by the encoding. -/
def fromRules (D : DerivationSystem J) (a : J → Pure.Sentence S) :
    Inst.CoHom (native.{u} D) (family.{u}.obj (rules D a)) where
  Φ := (Functor.const (Discrete Unit) (C := HolSig)).obj S
  ρ :=
    { app _ := corridor D a
      naturality _ _ _ := by
        change 𝟙 (nativeRoom.{u} D) ≫ corridor D a = corridor D a ≫ (rooms.{u} (rules D a)).map (𝟙 S)
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }

abbrev fromNative (D : DerivationSystem J) (code : J ↪ ℕ) :
    Inst.CoHom (native.{u} D) (family.{u}.obj (axioms D code)) :=
  fromRules D (sentence code)

theorem reduct_model {X : Syntactic.Theory (nativeER D)} (h : Realizes M a X.sentences) :
    reduct D a (AxiomFamily.model Pure.inst.{u} (rules D a) S (Discrete.mk M) h.models) = X :=
  Syntactic.Theory.ext (Set.ext h.valid_iff)

theorem expansive_of_realizes (h : ∀ X : Syntactic.Theory (nativeER D),
    ∃ M : Pure.Model.{u} S, Realizes M a X.sentences) : (fromRules.{u} D a).ModelExpansive :=
  fun _ N => let ⟨M, hm⟩ := h N.as.down
    ⟨AxiomFamily.model Pure.inst.{u} _ S (Discrete.mk M) hm.models,
      congrArg (fun X => Discrete.mk (ULift.up X)) (reduct_model hm)⟩

theorem modelExpansive (D : DerivationSystem J) (code : J ↪ ℕ) :
    (fromNative.{u} D code).ModelExpansive :=
  expansive_of_realizes fun X => ⟨_, realizes code X.sentences⟩

theorem native_entails (D : DerivationSystem J) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔ (nativeRoom.{u} D).Entails Γ j :=
  ⟨fun h N hn => N.as.down.closed _ ((nativeER D).mono hn h),
   fun h => h (Discrete.mk (ULift.up (Syntactic.generated (nativeER D) Γ)))
     (Syntactic.subset_generated (nativeER D) Γ)⟩

theorem entails_iff_of_expansive (h : (fromRules.{u} D a).ModelExpansive) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔ ((rooms.{u} (rules D a)).obj S).Entails (a '' Γ) (a j) :=
  (native_entails D Γ j).trans ((fromRules D a).entails_iff h (Discrete.mk ()) Γ j)

theorem entails_iff (D : DerivationSystem J) (code : J ↪ ℕ) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔
      ((rooms.{u} (axioms D code)).obj signature).Entails (sentence code '' Γ) (sentence code j) :=
  entails_iff_of_expansive (modelExpansive D code) Γ j

/-- The reverse implication uses soundness in the expanded native theories,
so it covers all rules of the embedded Pure kernel. -/
theorem derives_iff_of_expansive (h : (fromRules.{u} D a).ModelExpansive) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔ (logic.{0} (rules D a)).Derives S (a '' Γ) (a j) :=
  ⟨map_derives, fun d => (entails_iff_of_expansive h Γ j).mpr (logic_sound.{u} _ _ _ _ d)⟩

theorem derives_set_iff (D : DerivationSystem J) (code : J ↪ ℕ) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔
      (logic.{0} (axioms D code)).Derives signature (sentence code '' Γ) (sentence code j) :=
  derives_iff_of_expansive (modelExpansive.{0} D code) Γ j

theorem derives_iff (D : DerivationSystem J) (code : J ↪ ℕ) (Γ : List J) (j : J) :
    D.derives Γ j ↔ (logic.{0} (axioms D code)).Derives signature
      (sentence code '' {p | p ∈ Γ}) (sentence code j) :=
  (Structural.onSet_list D.derives_closed.weak Γ j).symm.trans (derives_set_iff D code _ j)

/-- A concrete semantics for the native judgments need only validate the
individual rules to produce theories. No completeness is implied. -/
def theoryOf {N : Type*} {sat : N → J → Prop} (h : D.LocallySound sat) (m : N) :
    Syntactic.Theory (nativeER D) where
  sentences := {j | sat m j}
  closed _ d := let ⟨_, hs, hd⟩ := d
    DerivationSystem.derives_soundFor h _ _ hd m hs

/-- The canonical expansion of one native theory. -/
noncomputable def expand (D : DerivationSystem J) (code : J ↪ ℕ)
    (X : Syntactic.Theory (nativeER D)) : ((rooms.{u} (axioms D code)).obj signature).Mod :=
  AxiomFamily.model Pure.inst.{u} _ _ (Discrete.mk (interpretationOf code X.sentences))
    (realizes code X.sentences).models

@[simp] theorem reduct_expand (D : DerivationSystem J) (code : J ↪ ℕ)
    (X : Syntactic.Theory (nativeER D)) :
    reduct D (sentence code) (expand.{u} D code X) = X :=
  reduct_model (realizes code X.sentences)

theorem sat_expand_iff (D : DerivationSystem J) (code : J ↪ ℕ)
    (X : Syntactic.Theory (nativeER D)) (j : J) :
    ((rooms.{u} (axioms D code)).obj signature).Sat (expand D code X) (sentence code j) ↔
      j ∈ X.sentences :=
  (realizes code X.sentences).valid_iff j

theorem concrete_iff (code : J ↪ ℕ) {N : Type*} {sat : N → J → Prop}
    (h : D.LocallySound sat) (m : N) (j : J) :
    ((rooms.{u} (axioms D code)).obj signature).Sat
      (expand D code (theoryOf h m)) (sentence code j) ↔ sat m j :=
  sat_expand_iff D code (theoryOf h m) j

end Silmaril.Logic.Isabelle.Logics.Ground
