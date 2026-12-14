module

public import Silmaril.Calculi.Forth.TypedInstitution.Erasure.Defs

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Logic.Institution

variable {T : Type} {X Y : Signature T} {k : Fragment} {D : Type*} {sig : D → Signature T}

theorem Sentence.erase_translate (f : X ⟶ Y) (s : Sentence k X) :
    (translate f s).erase = Institution.translate f.map s.erase := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> rfl

theorem Model.erase_reduct (f : X ⟶ Y) (m : Model Y sig) :
    (m.reduct f).erase = m.erase.reduct f.map := rfl

namespace Erasure

variable (B : RawObservation sig)

theorem sat_iff (m : Model X sig) (s : Sentence k X) :
    m.erase.Sat B s.erase ↔ m.Sat (all B k) s := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> rfl

/-- Erasure is an institution comorphism into the restricted raw models. -/
def toRaw (k : Fragment) : Inst.CoHom (all B k).institution (restricted B) where
  Φ := 𝟭 (Signature T)
  ρ :=
    { app _ := ⟨Sentence.erase, 𝟭 _, fun m s => sat_iff B m.as s⟩
      naturality _ _ f := Corridor.ext (funext (Sentence.erase_translate f)) rfl }

/-- The other leg keeps raw sentences and forgets typing of model realizations. -/
def restrictModels : Inst.CoHom (raw B) (restricted B) where
  Φ := 𝟭 (Signature T)
  ρ :=
    { app _ := ⟨id, Discrete.functor (fun m => Discrete.mk m.erase), fun _ _ => Iff.rfl⟩
      naturality _ _ _ := Corridor.ext rfl (Discrete.functor_ext fun _ => rfl) }

variable (legal : ∀ d, Typed.Shape T → B.Result d → Prop)

/-- Exact equivalence if the untyped comparison uses the same legal inputs. -/
theorem guarded_sat_iff (m : Model X sig) (s : Sentence k X) :
    m.Sat (guarded B k legal) s ↔ m.erase.Sat (atInput B legal s.input) s.erase := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> rfl

theorem all_implies_guarded (m : Model X sig) (s : Sentence k X) :
    m.Sat (all B k) s → m.Sat (guarded B k legal) s := by
  rcases s with ⟨i, _, a | a⟩
  · exact fun h => congrArg (fun A => {x | legal m.target i x ∧ x ∈ A}) h
  · exact fun h _ hx => ⟨hx.1, h hx.2⟩

end Erasure
end Silmaril.Calculi.Forth.TypedInstitution
