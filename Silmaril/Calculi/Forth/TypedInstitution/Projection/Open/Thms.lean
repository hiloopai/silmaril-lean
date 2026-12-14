module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Open.Defs
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Projection.Open

/-! Adequacy after projection and the stack-only interface of the original machine. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

open CategoryTheory
open Typed (Shape)

variable {T : Type} {X : Signature T} (m : Model X (sig (T := T))) {i o : Shape T}
  {O : OpenSystem T → Shape T → Shape T → Type*}
  (view : ∀ d i o, (raw T).Result d → O d i o → Prop)

theorem projected_eq (a : Arrow .general X i o) :
    m.behavior ((operational T).project view) a =
      m.behavior ((denotational T).project (fromLive view)) a :=
  Proofs.Calculi.Forth.TypedInstitution.Projection.projected_eq m view a

theorem projected_iff (s : Sentence .general X) :
    m.Sat ((operational T).project view) s ↔ m.Sat ((denotational T).project (fromLive view)) s := by
  rcases s with ⟨_, _, a | a⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, projected_eq] <;> rfl

def projectedIso : ((operational T).project view).rooms ≅
    ((denotational T).project (fromLive view)).rooms :=
  Observation.comparison _ _ (fun _ m => projected_iff m view)

/-- When every world is live it suffices to check the stack after
taking the untyped stack-only observation. -/
theorem stackOnly_live (live : ∀ w, m.target.policy.live w) (a : Arrow .general X i o)
    (out : Institution.stackOnly.Result m.target.system) :
    out ∈ m.behavior (stackOnly T) a ↔ Typed.Fits m.target.typing i out.1 ∧
      out ∈ Institution.stackOnly.behavior m.target.system (a.map m.names).code :=
  Proofs.Calculi.Forth.TypedInstitution.Projection.stackOnly_live m live a out

/-- On policy-compliant outcomes, the hidden fields are determined by
the visible ones if live worlds and per-tag faulting stores are unique. -/
theorem stackView_inj (d : OpenSystem T) (i o : Shape T)
    (live : {w | d.policy.live w}.Subsingleton)
    (fault : ∀ e, {s | d.policy.fault e s}.Subsingleton) :
    Set.InjOn (stackView d i o)
      {io | Typed.Open.StoreOK d.typing d.policy i io.1 ∧ Typed.Open.ReplyOK d.typing d.policy o io.2} :=
  Proofs.Calculi.Forth.TypedInstitution.Projection.stackView_inj d i o live fault

theorem stackOnly_iff (live : {w | m.target.policy.live w}.Subsingleton)
    (fault : ∀ e, {s | m.target.policy.fault e s}.Subsingleton) (s : Sentence .general X) :
    m.Sat (stackOnly T) s ↔ m.Sat (operational T) s :=
  m.sat_encode_iff (operational T) stackView s (stackView_inj m.target s.input s.output live fault)
    (fun a _ h => ⟨h.1, safe m a h⟩)

variable (p : Model X (Dialect.sig (T := T)))

theorem stack_lift (a : Arrow .general X i o) :
    p.lift.behavior (stackOnly T) a = p.behavior (Dialect.operational T) a := by
  let u : Institution.Model X.alphabet Presentation.sig := ⟨p.target.impl, p.names.map⟩
  exact Set.ext fun out => (stackOnly_live p.lift (fun _ => trivial) a out).trans
    (and_congr_right fun _ => Set.ext_iff.mp (u.behavior_lift a.code) out)

theorem stack_lift_iff (s : Sentence .general X) :
    p.lift.Sat (stackOnly T) s ↔ p.Sat (Dialect.operational T) s := by
  rcases s with ⟨_, _, a | a⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, stack_lift] <;> rfl

end Silmaril.Calculi.Forth.TypedInstitution.OpenSystem
