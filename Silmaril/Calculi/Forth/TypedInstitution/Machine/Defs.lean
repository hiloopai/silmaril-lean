module

public import Silmaril.Calculi.Forth.TypedInstitution.Erasure.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Interpretation.Defs
public import Silmaril.Calculi.Forth.Typed.Thms

/-! Typed interpretations of the reference Forth machine. Recursive definitions
are allowed. The finite fragment also has a total compositional interpretation. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Typed

/-- Agreement with a pure typed handler is required at every profile and tail. -/
structure Dialect (T : Type) where
  impl : Presentation
  spec : Spec impl.sig.Atom impl.sig.Op T
  calls : Signatures impl.sig.Name T
  checked : DictTyped spec calls impl.machine.dict
  handler : Handler spec Id
  implements : Models impl.machine handler

namespace Dialect

variable {T : Type} (d : Dialect T)

def sig : Signature T := ⟨d.impl.sig, d.spec, d.calls, d.impl.machine.dict⟩

/-- Deterministic operational adequacy gives coherence even with overlapping profiles. -/
theorem coherent : Coherent (X := d.sig) d.impl.machine.test d.handler := by
  intro _ _ _ p q; funext xs; apply Subtype.ext
  exact Except.ok.inj ((q.eval_iff d.implements xs).mp ((p.eval_iff d.implements xs).mpr rfl))

def algebra : Interpretation d.sig (KleisliCat Id) :=
  monadic d.impl.machine.test d.handler d.coherent

variable (T)

def raw : RawObservation (sig (T := T)) where
  Result d := Institution.legacy.Result d.impl
  behavior d := Institution.legacy.behavior d.impl

def legal (d : Dialect T) (i : Shape T) (io : (raw T).Result d) : Prop :=
  Fits d.spec i io.1

/-- Independent operational observations, with faults and input stacks. -/
def operational : Observation .general (sig (T := T)) :=
  Erasure.guarded (raw T) .general (legal T)

/-- Graph of the total typed denotation, retaining the raw input and output. -/
noncomputable def denotational : Observation .finite (sig (T := T)) :=
  Observation.ofFunctor (fun d => d.algebra.semantics) (fun d _ _ => (raw T).Result d)
    (fun d i _ f => {io | ∃ h : Fits d.spec i io.1, io.2 = .ok (f ⟨io.1, h⟩).val})

end Dialect
end Silmaril.Calculi.Forth.TypedInstitution
