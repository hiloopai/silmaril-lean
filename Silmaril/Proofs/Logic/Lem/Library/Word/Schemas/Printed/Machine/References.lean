module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Read

/-! # Recovering the qualified relation and negation heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Proofs
open Core Elaboration CrossTarget Observations
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) {a : Ty 0}

theorem global_eq (f : Closed (F d) a) (r : Ref (F d) 0) (e : f.erase = .global r)
    (x : Symbol d ⟨0, a⟩) (h : r.scheme = ⟨0, a⟩) (k : HEq r.sym x) : f = embed d x := by
  rcases r with ⟨s, y, σ⟩
  cases h
  cases eq_of_heq k
  have h : σ = Ty.param := funext fun i => i.elim0
  cases h
  exact Term.erase_injective (e.trans (Ref.erase_term _ _).symm)

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Proofs
