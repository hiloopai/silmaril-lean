module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Lift.Defs
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Open.Lift

/-! The lift is conservative even with the full observation of open replies. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Logic.Institution

variable {T : Type} {X : Signature T} (m : Model X (Dialect.sig (T := T)))

/-- On legal inputs no faults are possible, so retaining their stores
and adding a trivial world do not change satisfaction. -/
theorem Model.lift_iff (s : Sentence .general X) :
    m.lift.Sat (OpenSystem.operational T) s ↔ m.Sat (Dialect.operational T) s :=
  Proofs.Calculi.Forth.TypedInstitution.lift_sat m s

def Dialect.liftInstitution (T : Type) :
    Inst.Hom (Dialect.operational T).institution (OpenSystem.operational T).institution where
  Φ := 𝟭 (Signature T)
  η.app _ := ⟨id, Discrete.functor (fun m => Discrete.mk (Model.lift m)), fun m s => (m.as.lift_iff s).symm⟩
  η.naturality _ _ _ := Corridor.ext rfl (Discrete.functor_ext fun _ => rfl)

end Silmaril.Calculi.Forth.TypedInstitution
