module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Open.Defs

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.Projection

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution
open Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

variable {T : Type} {X : Signature T} (m : Model X (sig (T := T))) {i o : Typed.Shape T}
  {O : OpenSystem T → Typed.Shape T → Typed.Shape T → Type*}

theorem projected_eq (view : ∀ d i o, (raw T).Result d → O d i o → Prop)
    (a : Arrow .general X i o) :
    m.behavior ((operational T).project view) a =
      m.behavior ((denotational T).project (fromLive view)) a := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨⟨s, r⟩, run, see⟩
    let y : m.target.ReplyAt o := ⟨r, safe m a run⟩
    exact ⟨(⟨.ok s, run.1⟩, y), (ok_iff m a s run.1 y).mpr run, see⟩
  · rintro ⟨⟨⟨s | ⟨e, s⟩, hs⟩, y⟩, run, see⟩
    · exact ⟨(s, y.val), (ok_iff m a s hs y).mp run, see⟩
    · exact see.elim

theorem stackOnly_live (live : ∀ w, m.target.policy.live w) (a : Arrow .general X i o)
    (out : Institution.stackOnly.Result m.target.system) :
    out ∈ m.behavior (stackOnly T) a ↔ Typed.Fits m.target.typing i out.1 ∧
      out ∈ Institution.stackOnly.behavior m.target.system (a.map m.names).code := by
  constructor
  · rintro ⟨io, ⟨⟨fits, _⟩, run⟩, eq⟩
    exact ⟨eq ▸ fits, io, run, eq⟩
  · rintro ⟨fits, io, run, rfl⟩
    exact ⟨io, ⟨⟨fits, live _⟩, run⟩, rfl⟩

theorem stackView_inj (d : OpenSystem T) (i o : Typed.Shape T)
    (live : {w | d.policy.live w}.Subsingleton)
    (fault : ∀ e, {s | d.policy.fault e s}.Subsingleton) :
    Set.InjOn (stackView d i o)
      {io | Typed.Open.StoreOK d.typing d.policy i io.1 ∧ Typed.Open.ReplyOK d.typing d.policy o io.2} := by
  rintro ⟨⟨xs, w⟩, r⟩ ⟨sx, hr⟩ ⟨⟨ys, v⟩, t⟩ ⟨sy, ht⟩ eq
  obtain ⟨hs, ho⟩ := Prod.mk.inj eq
  change xs = ys at hs
  have hw : w = v := live sx.2 sy.2
  subst ys
  subst v
  apply congrArg (Prod.mk _)
  rcases r with ⟨xs, w⟩ | ⟨e, s⟩ <;> rcases t with ⟨ys, v⟩ | ⟨f, u⟩
  · have h : xs = ys := Except.ok.inj ho
    have hv : w = v := live hr.2 ht.2
    subst ys; subst v; rfl
  · cases ho
  · cases ho
  · have h : e = f := Except.error.inj ho
    subst f
    exact congrArg (Effects.Reply.error e) (fault e hr ht)

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.Projection
