module

public import Silmaril.Calculi.Forth.TypedInstitution.Machine.Defs

/-! Adequacy and safety on the legal stacks of the target dialect. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Dialect

open CategoryTheory Typed

variable {T : Type} {X : Signature T} {i o : Shape T} (m : Model X (sig (T := T)))

/-- Recursive programs cannot fault on a legal input. No termination premise. -/
theorem safe (a : Arrow .general X i o) {io : (raw T).Result m.target}
    (h : io ∈ m.behavior (operational T) a) : Returns m.target.spec o io.2 := by
  obtain ⟨p⟩ := (a.map m.names).typed
  exact eval_safe m.target.checked m.target.implements.safe (.mk h.1 p .nil) h.2

/-- Full equivalence, including existence of a result, on each legal input. -/
theorem eval_iff (d : Dialect T) (a : Arrow .finite d.sig i o) (x : Stack d.spec i) (r) :
    Eval d.impl.machine ⟨a.code, x.val, []⟩ r ↔ r = .ok (d.algebra.eval a x).val :=
  a.expansion.eval_iff d.implements x

theorem adequate (a : Arrow .finite X i o) :
    m.behavior (operational T).finite a = m.behavior (denotational T) a := by
  apply Set.ext; intro io
  exact ⟨fun ⟨h, r⟩ => ⟨h, (eval_iff m.target (a.map m.names) ⟨io.1, h⟩ io.2).mp r⟩,
    fun ⟨h, e⟩ => ⟨h, (eval_iff m.target (a.map m.names) ⟨io.1, h⟩ io.2).mpr e⟩⟩

theorem satisfaction_iff (s : Sentence .finite X) :
    m.Sat (operational T).finite s ↔ m.Sat (denotational T) s := by
  rcases s with ⟨_, _, a | a⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, adequate] <;> rfl

/-- Identity on sentences and models. One institution uses the machine,
the other the category of typed stack functions. -/
noncomputable def adequacyIso (T : Type) : (operational T).finite.rooms ≅ (denotational T).rooms :=
  Observation.comparison _ _ (fun _ m => satisfaction_iff m)

end Silmaril.Calculi.Forth.TypedInstitution.Dialect
