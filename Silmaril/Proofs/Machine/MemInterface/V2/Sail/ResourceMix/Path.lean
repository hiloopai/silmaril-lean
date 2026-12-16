module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Proofs

open Extension (sum)

variable {I A B : Interface.{0, 0}} {T E F G S : Type}
    {H : Control.Handler I T E S} {K : Control.Handler A T F S} {env : S → S → Prop}

theorem transport (f : Letter I T E → Letter A T F)
    (same : ∀ a, (f a).step ⟨S, K, env⟩ = a.step ⟨S, H, env⟩) (p : Sentence I T E) :
    holds ⟨S, K, env⟩ (p.map f) ↔ holds ⟨S, H, env⟩ p := by
  have paths (w : List (Letter I T E)) :
      path ⟨S, K, env⟩ (w.map f) = path ⟨S, H, env⟩ w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      funext s u
      simp only [List.map_cons, path, same, ih]
  simp [holds, Sentence.map, paths]

theorem insert_step (X : Model I A B T E F G) (a : Letter (sum I B) T (E ⊕ G)) :
    (insert a).step (joint.obj X) = a.step (realize.obj (keepRight.obj X)) := by
  cases a with
  | env => rfl
  | call t c r e => cases c <;> cases e <;> rfl

theorem square (p : Sentence I T E) :
    ((p.map add).map add : Sentence (sum (sum I A) B) T ((E ⊕ F) ⊕ G)) =
      (p.map add).map insert := by
  have eq : (add ∘ add : Letter I T E → Letter (sum (sum I A) B) T ((E ⊕ F) ⊕ G)) =
      insert ∘ add := by
    funext a
    cases a <;> rfl
  simp only [Sentence.map, List.map_map, Function.comp_def] at *
  rw [eq]

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Proofs
