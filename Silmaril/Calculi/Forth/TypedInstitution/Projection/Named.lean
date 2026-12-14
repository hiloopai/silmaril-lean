module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Machine.Thms

/-! The existing compiler that hides primitive and branch instructions
behind dictionary names preserves typed observations on the same inputs. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Dialect

variable {T : Type} {X : Signature T} (m : Model X (sig (T := T)))

def presentation : Institution.Model X.alphabet Presentation.sig :=
  ⟨m.target.impl, m.names.map⟩

def namedAt (i : Typed.Shape T) (ws : List (Presentation.namedSig X.alphabet).Word) :
    Set ((raw T).Result m.target) :=
  {io | legal T m.target i io ∧ io ∈ (presentation m).hidden.behavior Institution.legacy ws}

theorem named_exact (i : Typed.Shape T) (ws : List X.alphabet.Word) :
    namedAt m i (Institution.hidden ws) = id '' m.erase.behavior (Erasure.atInput (raw T) (legal T) i) ws := by
  rw [Set.image_id]
  exact Set.ext fun io => and_congr_right fun _ =>
    Set.ext_iff.mp ((presentation m).behavior_hidden ws) io

/-- No type assertion on the compiler's private dictionary is needed. -/
theorem named_iff (s : Sentence .general X) :
    (s.erase.map Institution.hidden).Holds (namedAt m s.input) ↔ m.Sat (operational T) s :=
  (m.erase.sat_map_iff (Erasure.atInput (raw T) (legal T) s.input) Institution.hidden _ id
    Function.injective_id (named_exact m s.input) s.erase).trans
    (Erasure.guarded_sat_iff (raw T) (legal T) m s).symm

end Silmaril.Calculi.Forth.TypedInstitution.Dialect
