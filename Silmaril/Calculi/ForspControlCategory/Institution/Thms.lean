module

public import Silmaril.Calculi.ForspControlCategory.Institution.Defs
public import Silmaril.Calculi.ForspControlCategory.Category.Thms
import Silmaril.Proofs.Calculi.ForspControlCategory.Institution
import Silmaril.Proofs.Calculi.ForspControlCategory.Judgments

/-! # The finite-success compiler comorphism and the Forsp model restriction -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.Isotope.LambdaSSA (Region)

variable {α Φ Ψ : Type}

theorem Profile.model_reduct (M : Profile α Ψ) (f : Φ → Ψ) :
    (M.reduct f).model = M.model.reduct (alphabetMap α f) :=
  Proofs.profile_reduct M f

theorem Profile.behavior_entry (M : Profile α Φ) (r : Region Φ) :
    M.model.behavior (compileEntry r) = M.native.behavior r :=
  Proofs.behavior_entry M r

/-- Both equations and inclusions of finite output sets. -/
theorem Profile.satisfaction (M : Profile α Φ) (φ : Sentence Φ) :
    M.model.Sat (compileSentence α φ) ↔ M.native.Sat φ :=
  Proofs.compile_sat M φ

/-- Every source interpretation has a target profile, including partial
and nondeterministic interpretations. -/
theorem Native.profile_native (M : Native α Φ) : M.profile.native = M := rfl

theorem valid_iff (φ : Sentence Φ) :
    (∀ M : Native α Φ, M.Sat φ) ↔ (∀ N : Profile α Φ, N.model.Sat (compileSentence α φ)) :=
  ⟨fun h N => (N.satisfaction φ).mpr (h N.native),
    fun h M => (M.profile.satisfaction φ).mp (h M.profile)⟩

theorem Native.satisfaction (M : Native α Ψ) (f : Φ → Ψ) (φ : Sentence Φ) :
    M.Sat (translate f φ) ↔ (M.reduct f).Sat φ :=
  Proofs.native_sat M f φ

theorem translate_id : translate (id : Φ → Φ) = id := Proofs.translate_id

theorem translate_comp {Ω : Type} (f : Φ → Ψ) (g : Ψ → Ω) :
    translate (g ∘ f) = translate g ∘ translate f :=
  Proofs.translate_comp f g

theorem compileSentence_natural (f : Φ → Ψ) :
    compileSentence α ∘ translate f = ForspCategory.translate (alphabetMap α f) ∘ compileSentence α :=
  Proofs.natural f

def nativeCorridor (α : Type) (f : Φ → Ψ) : nativeRoom α Φ ⟶ nativeRoom α Ψ :=
  ⟨translate f, Discrete.functor (fun M => Discrete.mk (Native.reduct f M)),
    fun M φ => M.as.satisfaction f φ⟩

def nativeRooms (α : Type) : Type ⥤ Room.{0, 1, 1} where
  obj := nativeRoom α
  map f := nativeCorridor α f
  map_id _ := Corridor.ext translate_id (Discrete.functor_ext fun _ => rfl)
  map_comp f g := Corridor.ext (translate_comp f g) (Discrete.functor_ext fun _ => rfl)

def targetCorridor (α : Type) (f : Φ → Ψ) : targetRoom α Φ ⟶ targetRoom α Ψ :=
  ⟨ForspCategory.translate (alphabetMap α f), Discrete.functor (fun M => Discrete.mk (Profile.reduct f M)),
    fun M φ => (ForspCategory.Model.satisfaction _ M.as.model φ).trans
      (iff_of_eq (congrArg (fun N => N.Sat φ) (M.as.model_reduct f).symm))⟩

def targetRooms (α : Type) : Type ⥤ Room.{0, 1, 1} where
  obj := targetRoom α
  map f := targetCorridor α f
  map_id Φ := Corridor.ext
    ((congrArg ForspCategory.translate (alphabetMap_id α Φ)).trans (ForspCategory.translate_id _))
    (Discrete.functor_ext fun _ => rfl)
  map_comp f g := Corridor.ext
    ((congrArg ForspCategory.translate (alphabetMap_comp α f g)).trans (ForspCategory.translate_comp _ _))
    (Discrete.functor_ext fun _ => rfl)

def nativeInstitution (α : Type) : Inst.{1, 0, 0, 1, 1} where
  Sign := Type
  I := nativeRooms α

def targetInstitution (α : Type) : Inst.{1, 0, 0, 1, 1} where
  Sign := Type
  I := targetRooms α

def compilation (α : Type) : nativeRooms α ⟶ targetRooms α where
  app _ := ⟨compileSentence α, Discrete.functor (fun M => Discrete.mk (Profile.native M)),
    fun M φ => M.as.satisfaction φ⟩
  naturality _ _ f := Corridor.ext (compileSentence_natural f) (Discrete.functor_ext fun _ => rfl)

/-- Over the same public opcodes, compile both sides of a comparison
and reduce the target instruction relation to its public interpretation. -/
def comorphism (α : Type) : (nativeInstitution α).CoHom (targetInstitution α) :=
  ⟨𝟭 Type, compilation α⟩

/-- Comparison with the shared institution. Sentences stay unchanged and
profiles are sent to concrete Forsp models, naturally in the opcode type. -/
def restriction (α : Type) : alphabets α ⋙ ForspCategory.rooms ⟶ targetRooms α where
  app _ := ⟨id, Discrete.functor (fun M => Discrete.mk (Profile.model M)), fun _ _ => Iff.rfl⟩
  naturality _ _ f := Corridor.ext rfl
    (Discrete.functor_ext fun M => congrArg Discrete.mk (M.model_reduct f).symm)

/-! ## Satisfaction at the interfaces of the program category -/

variable {m n : Nat} {a b : Entries Φ m} (M : Profile α Φ)

theorem Profile.behavior_compile (ha : Bounded M.native.input M.native.instr a n) :
    (M.atPorts m n).behavior (compile a) = (sourceRel M.native.input M.native.instr a n).rel :=
  Proofs.behavior_compile M ha

theorem Profile.ports_eq (ha : Bounded M.native.input M.native.instr a n)
    (hb : Bounded M.native.input M.native.instr b n) :
    (M.atPorts m n).Sat (.eq (compile a) (compile b)) ↔ sourceArrow ha = sourceArrow hb :=
  Proofs.ports_eq M ha hb

theorem Profile.ports_le (ha : Bounded M.native.input M.native.instr a n)
    (hb : Bounded M.native.input M.native.instr b n) :
    (M.atPorts m n).Sat (.le (compile a) (compile b)) ↔
      (sourceArrow ha).val.rel ⊆ (sourceArrow hb).val.rel := by
  change (M.atPorts m n).behavior _ ⊆ (M.atPorts m n).behavior _ ↔ _
  rw [M.behavior_compile ha, M.behavior_compile hb]; rfl

end Silmaril.Calculi.ForspControlCategory
