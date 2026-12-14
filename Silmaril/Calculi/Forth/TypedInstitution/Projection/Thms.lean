module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Defs
public import Silmaril.Calculi.Forth.Institution.Languages.Thms

/-! Relational projection preserves truth. Exact encodings reflect it
when distinct reachable observations have distinct images. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Logic.Institution
open Typed (Shape)

variable {T : Type} {X : Signature T} {D : Type*} {sig : D → Signature T} {k : Fragment}
  {i o : Shape T} (m : Model X sig) {B : Observation k sig}
  {O : D → Shape T → Shape T → Type*} (view : ∀ d i o, B.Result d i o → O d i o → Prop)

theorem Model.le_project {a b : Arrow k X i o} (h : m.Sat B ⟨i, o, .le a b⟩) :
    m.Sat (B.project view) ⟨i, o, .le a b⟩ :=
  fun _ ⟨x, hx, hv⟩ => ⟨x, h hx, hv⟩

theorem Model.sat_project {s : Sentence k X} (h : m.Sat B s) : m.Sat (B.project view) s := by
  rcases s with ⟨_, _, a | a⟩
  · exact Set.Subset.antisymm (m.le_project view h.subset) (m.le_project view h.superset)
  · exact m.le_project view h

/-- A compiler may require typing evidence. The image condition then
ranges over just the arrows at the supplied endpoints. -/
theorem Model.sat_map_iff (B : Observation k sig) {C : Type} {R : Type*}
    (compile : Arrow k X i o → C) (obs : C → Set R) (f : B.Result m.target i o → R)
    {U : Set (B.Result m.target i o)} (inj : Set.InjOn f U)
    (covers : ∀ a : Arrow k X i o, m.behavior B a ⊆ U)
    (exactImage : ∀ a, obs (compile a) = f '' m.behavior B a)
    (s : Observational.Sentence (Arrow k X i o)) :
    (s.map compile).Holds obs ↔ m.Sat B ⟨i, o, s⟩ := by
  cases s <;> simp only [Observational.Sentence.map, Observational.Sentence.Holds, Sat, exactImage]
  · exact inj.image_eq_image_iff (covers _) (covers _)
  · exact inj.image_subset_image_iff (covers _) (covers _)

variable (B) (f : ∀ d i o, B.Result d i o → O d i o)

/-- Reflection is a property of the current model and endpoints. -/
theorem Model.sat_encode_iff (s : Sentence k X)
    {U : Set (B.Result m.target s.input s.output)} (inj : Set.InjOn (f m.target s.input s.output) U)
    (covers : ∀ a : Arrow k X s.input s.output, m.behavior B a ⊆ U) :
    m.Sat (B.encode f) s ↔ m.Sat B s := by
  simpa only [Observational.Sentence.map_id, id_eq, Model.Sat] using
    m.sat_map_iff B id (m.behavior (B.encode f)) (f m.target s.input s.output)
      inj covers (fun _ => rfl) s.assertion

def Observation.encodingIso (U : ∀ d i o, Set (B.Result d i o))
    (inj : ∀ d i o, Set.InjOn (f d i o) (U d i o))
    (covers : ∀ d i o (a : Arrow k (sig d) i o), B.behavior d a ⊆ U d i o) :
    (B.encode f).rooms ≅ B.rooms :=
  Observation.comparison _ _ fun _ m s =>
    m.sat_encode_iff B f s (inj _ _ _) (fun a => covers _ _ _ (a.map m.names))

/-- Reuse a compiler theorem on raw code with the same guard and projection. -/
theorem Erasure.compiled_iff (A : RawObservation sig) (legal : ∀ d, Shape T → A.Result d → Prop)
    (v : ∀ d i o, A.Result d → O d i o → Prop) (s : Sentence k X)
    {C : Type} {R : Type*} (compile : List X.alphabet.Word → C) (obs : C → Set R)
    (enc : O m.target s.input s.output → R) (one : Function.Injective enc)
    (image : ∀ ws, obs (compile ws) = enc '' m.erase.behavior (projected A legal v s.input s.output) ws) :
    (s.erase.map compile).Holds obs ↔ m.Sat ((guarded A k legal).project v) s :=
  (m.erase.sat_map_iff _ compile obs enc one image s.erase).trans (projected_sat_iff A legal v m s).symm

end Silmaril.Calculi.Forth.TypedInstitution
