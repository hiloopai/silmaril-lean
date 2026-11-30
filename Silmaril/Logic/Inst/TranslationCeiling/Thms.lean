module

public import Silmaril.Logic.Inst.TranslationCeiling.Defs
import Silmaril.Logic.Inst.Core.Thms

public section

namespace Silmaril.Inst

open CategoryTheory

universe u₁ v₁ u₂ v₂ u₃ v₃ w m₁ m₂

variable {A : Institution.{u₁, v₁, w, m₁, m₂}} {B : Institution.{u₂, v₂, w, m₁, m₂}}
  {C : Institution.{u₃, v₃, w, m₁, m₂}} {X Y : Type*}

theorem mem_satisfactionCeiling_iff (f : Comorphism A B) (S : A.Sign)
    (sentence : X → A.Sen S) (model : Y → B.Mod (f.sig S)) (x : X) (y : Y) :
    (x, y) ∈ satisfactionCeiling f S sentence model ↔ A.Sat (f.mod S (model y)) (sentence x) :=
  f.sat_sen_iff S (model y) (sentence x)

/-- Along a signature morphism, translating the sentence or reducing the
interpreted model gives the same ceiling. -/
theorem satisfactionCeiling_map (f : Comorphism A B) {S S' : A.Sign} (σ : S ⟶ S')
    (sentence : X → A.Sen S) (model : Y → B.Mod (f.sig S')) :
    satisfactionCeiling f S' (A.map σ ∘ sentence) model =
      satisfactionCeiling f S sentence (B.reduct (f.Φ.map σ) ∘ model) :=
  Set.ext fun ⟨x, y⟩ => by
    change B.Sat (model y) (f.sen S' (A.map σ (sentence x))) ↔ _
    rw [f.sen_map]
    exact Institution.sat_map_iff (f.Φ.map σ) (model y) (f.sen S (sentence x))

/-- The intermediate model is the reduct of the very same target model along
the second comorphism. Its sentence is the translation along the first. -/
theorem satisfactionCeiling_comp (f : Comorphism A B) (g : Comorphism B C) (S : A.Sign)
    (sentence : X → A.Sen S) (model : Y → C.Mod (g.sig (f.sig S))) :
    satisfactionCeiling (f ≫ᶜ g) S sentence model =
      satisfactionCeiling f S sentence (g.mod (f.sig S) ∘ model) :=
  Set.ext fun ⟨x, y⟩ => g.sat_sen_iff (f.sig S) (model y) (f.sen S (sentence x))

/-- An intermediate artifact may carry its own model interpretation. A second
leg can extend the first ceiling when its target reduct agrees with that model
on each related pair. -/
theorem satisfactionCeiling_comp_le {Z : Type*} (f : Comorphism A B) (g : Comorphism B C)
    (S : A.Sign) (sentence : X → A.Sen S) (middle : Y → B.Mod (f.sig S))
    (target : Z → C.Mod (g.sig (f.sig S))) {R : SetRel Y Z}
    (agrees : ∀ {y z}, (y, z) ∈ R → middle y = g.mod (f.sig S) (target z)) :
    (satisfactionCeiling f S sentence middle).comp R ≤
      satisfactionCeiling (f ≫ᶜ g) S sentence target := by
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
  rw [satisfactionCeiling_comp]
  simpa only [satisfactionCeiling, Set.mem_ofPred_eq, Function.comp_apply, ← agrees hyz] using hxy

end Silmaril.Inst
