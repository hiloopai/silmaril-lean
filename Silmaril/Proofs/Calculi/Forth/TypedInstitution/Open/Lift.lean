module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Lift.Defs

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution

variable {T : Type} {X : Signature T} (m : Model X (Dialect.sig (T := T)))
  {i o : Typed.Shape T} (a b : Arrow .general X i o)

private theorem ok (xs ys : List m.target.impl.sig.Atom) :
    (⟨xs, ()⟩, .ok ⟨ys, ()⟩) ∈ m.lift.behavior (OpenSystem.operational T) a ↔
      (xs, .ok ys) ∈ m.behavior (Dialect.operational T) a := by
  have eq := Effects.eval_ofMachine m.target.impl.machine
    (.start (a.map m.names).code xs ()) (.ok ys)
  constructor
  · rintro ⟨⟨hs, _⟩, hr⟩
    exact ⟨hs, eq.mpr ⟨_, hr, rfl⟩⟩
  · rintro ⟨hs, hr⟩
    obtain ⟨⟨zs, ⟨⟩⟩ | ⟨e, st⟩, run, out⟩ := eq.mp hr
    · cases Except.ok.inj out; exact ⟨⟨hs, trivial⟩, run⟩
    · cases out

theorem lift_le :
    m.lift.Sat (OpenSystem.operational T) ⟨_, _, .le a b⟩ ↔
      m.Sat (Dialect.operational T) ⟨_, _, .le a b⟩ := by
  constructor
  · rintro h ⟨xs, r⟩ ha
    cases r with
    | ok ys => exact (ok m b xs ys).mp (h ((ok m a xs ys).mpr ha))
    | error e => exact (Dialect.safe m a ha).elim
  · rintro h ⟨⟨xs, ⟨⟩⟩, r⟩ ha
    cases r with
    | ok st => exact (ok m b xs st.stack).mpr (h ((ok m a xs st.stack).mp ha))
    | error e st => exact (OpenSystem.safe m.lift a ha).elim

theorem lift_sat (s : Sentence .general X) :
    m.lift.Sat (OpenSystem.operational T) s ↔ m.Sat (Dialect.operational T) s := by
  rcases s with ⟨_, _, ⟨p, q⟩ | ⟨p, q⟩⟩
  · exact ⟨fun h => Set.Subset.antisymm ((lift_le m p q).mp h.subset) ((lift_le m q p).mp h.superset),
      fun h => Set.Subset.antisymm ((lift_le m p q).mpr h.subset) ((lift_le m q p).mpr h.superset)⟩
  · exact lift_le m p q

end Silmaril.Proofs.Calculi.Forth.TypedInstitution
