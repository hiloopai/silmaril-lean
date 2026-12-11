module

public import Silmaril.Calculi.ForspControlCategory.Ports.Defs
public import Silmaril.Calculi.ForspCategory.Alphabet.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

/-! # Source opcode maps act on Forsp literals -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory

open CategoryTheory ForspControl

variable {α Φ Ψ Ω : Type}

def mapData (f : Φ → Ψ) : Data α Φ → Data α Ψ
  | .val v => .val v
  | .opcode i => .opcode (f i)
  | .index i => .index i

abbrev signature (α Φ : Type) : ForspCategory.Signature := ⟨Name, Data α Φ, Prim, .quote⟩

/-- Symbols, quoted control words and primitive names are unchanged.
No injectivity of the opcode map is required. -/
def alphabetMap (α : Type) (f : Φ → Ψ) : signature α Φ ⟶ signature α Ψ :=
  ⟨⟨id, mapData f, id, id⟩, fun _ _ h => h, rfl⟩

theorem alphabetMap_id (α Φ : Type) : alphabetMap α (id : Φ → Φ) = 𝟙 _ := by
  have h : mapData (α := α) (id : Φ → Φ) = id := funext fun x => by cases x <;> rfl
  unfold alphabetMap; rw [h]; rfl

theorem alphabetMap_comp (α : Type) (f : Φ → Ψ) (g : Ψ → Ω) :
    alphabetMap α (g ∘ f) = alphabetMap α f ≫ alphabetMap α g := by
  have h : mapData (α := α) (g ∘ f) = mapData g ∘ mapData f := funext fun x => by cases x <;> rfl
  unfold alphabetMap; rw [h]; rfl

def alphabets (α : Type) : Type ⥤ ForspCategory.Signature where
  obj := signature α
  map f := alphabetMap α f
  map_id Φ := alphabetMap_id α Φ
  map_comp f g := alphabetMap_comp α f g

end Silmaril.Calculi.ForspControlCategory
