module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Interpretation
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Open.Adequacy

/-! Operational, categorical and tree-return institutions for recursive typed Forth. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

open CategoryTheory
open Typed (Shape)

variable {T : Type} {X : Signature T} (m : Model X (sig (T := T))) {i j o : Shape T}
  (a b : Arrow .general X i o)

theorem le_iff :
    m.Sat (operational T) ⟨i, o, .le a b⟩ ↔ (meaning m a).rel ⊆ (meaning m b).rel :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.le_iff m a b

/-- Full operational equality is the kernel of the typed relational functor. -/
theorem eq_iff :
    m.Sat (operational T) ⟨i, o, .eq a b⟩ ↔ meaning m a = meaning m b :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.eq_iff m a b

theorem satisfaction_iff (s : Sentence .general X) :
    m.Sat (operational T) s ↔ m.Sat (denotational T) s := by
  rcases s with ⟨_, _, ⟨p, q⟩ | ⟨p, q⟩⟩
  · exact (eq_iff m p q).trans ⟨congrArg RelCat.Hom.rel, RelCat.Hom.ext _ _⟩
  · exact le_iff m p q

/-- The untyped comparison uses the same live worlds and legal stacks. -/
theorem erased_iff (s : Sentence .general X) :
    m.Sat (denotational T) s ↔ m.erase.Sat (Erasure.atInput (raw T) (legal T) s.input) s.erase :=
  (satisfaction_iff m s).symm.trans (Erasure.guarded_sat_iff _ _ m s)

def adequacyIso (T : Type) : (operational T).rooms ≅ (denotational T).rooms :=
  Observation.comparison _ _ (fun _ m => satisfaction_iff m)

theorem tree_adequate : m.behavior (returns T) a = m.behavior (operational T) a :=
  Set.ext (fun _ => and_congr_right fun _ => Denotation.returns_iff)

theorem tree_iff (s : Sentence .general X) :
    m.Sat (returns T) s ↔ m.Sat (operational T) s := by
  rcases s with ⟨_, _, p | p⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, tree_adequate] <;> rfl

noncomputable def returnsIso (T : Type) : (returns T).rooms ≅ (operational T).rooms :=
  Observation.comparison _ _ (fun _ m => tree_iff m)

variable {p p' : Arrow .general X i j} {q q' : Arrow .general X j o}

/-- Full finite-outcome refinement is preserved by sequential composition. -/
theorem le_seq (hp : m.Sat (operational T) ⟨_, _, .le p p'⟩)
    (hq : m.Sat (operational T) ⟨_, _, .le q q'⟩) :
    m.Sat (operational T) ⟨_, _, .le (p.seq q) (p'.seq q')⟩ := by
  rw [le_iff, meaning_seq, meaning_seq]
  exact fun _ ⟨y, h, k⟩ => ⟨y, (le_iff m p p').mp hp h, (le_iff m q q').mp hq k⟩

theorem eq_seq (hp : m.Sat (operational T) ⟨_, _, .eq p p'⟩)
    (hq : m.Sat (operational T) ⟨_, _, .eq q q'⟩) :
    m.Sat (operational T) ⟨_, _, .eq (p.seq q) (p'.seq q')⟩ := by
  rw [eq_iff, meaning_seq, meaning_seq, (eq_iff m p p').mp hp, (eq_iff m q q').mp hq]

end Silmaril.Calculi.Forth.TypedInstitution.OpenSystem
