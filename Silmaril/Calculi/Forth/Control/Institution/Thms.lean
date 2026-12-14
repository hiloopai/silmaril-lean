module

public import Silmaril.Calculi.Forth.Control.Institution.Defs
public import Silmaril.Calculi.Forth.Control.Category.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Institution

/-! # Compile finite-output equations and refinements into the Forth institution -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.Isotope.LambdaSSA (Region)
open ForspControlCategory (Native Sentence Entries Bounded sourceRel sourceArrow nativeRooms nativeInstitution)

variable {α Φ Ψ : Type}

theorem Profile.model_reduct (M : Profile α Ψ) (f : Φ → Ψ) :
    (M.reduct f).model = M.model.reduct (alphabetMap α f) :=
  Proofs.model_reduct M f

theorem Profile.behavior_entry (M : Profile α Φ) (r : Region Φ) :
    M.model.behavior (entries α) (entry r) = M.native.behavior r :=
  Proofs.behavior_entry M r

theorem Profile.satisfaction (M : Profile α Φ) (φ : Sentence Φ) :
    M.model.Sat (entries α) (compileSentence α φ) ↔ M.native.Sat φ :=
  Proofs.satisfaction M φ

theorem canonical_native (M : Native α Φ) : (canonical M).native = M := rfl

/-- All native models have a concrete back end, including partial and
nondeterministic instruction relations. -/
theorem valid_iff (φ : Sentence Φ) :
    (∀ M : Native α Φ, M.Sat φ) ↔
      (∀ N : Profile α Φ, N.model.Sat (entries α) (compileSentence α φ)) :=
  ⟨fun h N => (N.satisfaction φ).mpr (h N.native),
    fun h M => ((canonical M).satisfaction φ).mp (h (canonical M))⟩

theorem compileSentence_natural (f : Φ → Ψ) :
    compileSentence α ∘ ForspControlCategory.translate f =
      Institution.translate (alphabetMap α f) ∘ compileSentence α :=
  Proofs.natural f

def targetCorridor (α : Type) (f : Φ → Ψ) : targetRoom α Φ ⟶ targetRoom α Ψ :=
  ⟨Institution.translate (alphabetMap α f), Discrete.functor (fun M => Discrete.mk (Profile.reduct f M)),
    fun M φ => (Institution.Model.satisfaction (entries α) _ M.as.model φ).trans
      (iff_of_eq (congrArg (fun N => N.Sat (entries α) φ) (M.as.model_reduct f).symm))⟩

def targetRooms (α : Type) : Type ⥤ Room.{0, 1, 1} where
  obj := targetRoom α
  map f := targetCorridor α f
  map_id Φ := Corridor.ext
    ((congrArg Institution.translate (alphabetMap_id α Φ)).trans (Institution.translate_id _))
    (Discrete.functor_ext fun _ => rfl)
  map_comp f g := Corridor.ext
    ((congrArg Institution.translate (alphabetMap_comp α f g)).trans (Institution.translate_comp _ _))
    (Discrete.functor_ext fun _ => rfl)

def targetInstitution (α : Type) : Inst.{1, 0, 0, 1, 1} where
  Sign := Type
  I := targetRooms α

def compilation (α : Type) : nativeRooms α ⟶ targetRooms α where
  app _ := ⟨compileSentence α, Discrete.functor (fun M => Discrete.mk (Profile.native M)),
    fun M φ => M.as.satisfaction φ⟩
  naturality _ _ f := Corridor.ext (compileSentence_natural f) (Discrete.functor_ext fun _ => rfl)

def comorphism (α : Type) : (nativeInstitution α).CoHom (targetInstitution α) :=
  ⟨𝟭 Type, compilation α⟩

/-- Keep all Forth equations and inclusions. Restrict interpretations to
profiles that preserve the structural words and interpret public opcodes. -/
def restriction (α : Type) : alphabets α ⋙ (entries α).rooms ⟶ targetRooms α where
  app _ := ⟨id, Discrete.functor (fun M => Discrete.mk (Profile.model M)), fun _ _ => Iff.rfl⟩
  naturality _ _ f := Corridor.ext rfl
    (Discrete.functor_ext fun M => congrArg Discrete.mk (M.model_reduct f).symm)

variable {m n : Nat} {a b : Entries Φ m} (M : Profile α Φ)

/-- Observation at specified ports needs no bound. Composition of the
resulting arrows uses bounds to exclude all other successful outputs. -/
theorem Profile.behavior_compile (a : Entries Φ m) :
    M.model.behavior (ports α m n) (compile a) = (sourceRel M.native.input M.native.instr a n).rel :=
  Proofs.behavior_compile M a

theorem Profile.ports_eq (ha : Bounded M.native.input M.native.instr a n)
    (hb : Bounded M.native.input M.native.instr b n) :
    M.model.Sat (ports α m n) (.eq (compile a) (compile b)) ↔ sourceArrow ha = sourceArrow hb := by
  change M.model.behavior (ports α m n) _ = M.model.behavior (ports α m n) _ ↔ _
  rw [M.behavior_compile a, M.behavior_compile b]
  exact ⟨fun h => Subtype.ext (RelCat.Hom.ext _ _ h), fun h => congrArg (fun f => f.val.rel) h⟩

theorem Profile.ports_le (ha : Bounded M.native.input M.native.instr a n)
    (hb : Bounded M.native.input M.native.instr b n) :
    M.model.Sat (ports α m n) (.le (compile a) (compile b)) ↔
      (sourceArrow ha).val.rel ⊆ (sourceArrow hb).val.rel := by
  change M.model.behavior (ports α m n) _ ⊆ M.model.behavior (ports α m n) _ ↔ _
  rw [M.behavior_compile a, M.behavior_compile b]
  rfl

theorem Profile.realizes_compile (h : Bounded M.native.input M.native.instr a n) :
    Realizes M.target.rel (Alphabet.mapCode M.model.names (compile a))
      (sourceRel M.native.input M.native.instr a n) :=
  Proofs.realizes_compile M h

/-- Composition is an equation in the Forth institution, including when
public opcodes are aliased or renamed. -/
theorem Profile.link_eq {l : Nat} {c : Entries Φ n}
    (ha : Bounded M.native.input M.native.instr a n) (hc : Bounded M.native.input M.native.instr c l) :
    M.model.Sat (ports α m l) (.eq (compile (ForspControlCategory.link a c)) (compile a ++ compile c)) :=
  Proofs.link_eq M ha hc

end Silmaril.Calculi.Forth.Control
