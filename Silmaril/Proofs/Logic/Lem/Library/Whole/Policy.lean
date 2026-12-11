module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

namespace Silmaril.Logic.Lem.Library.Whole.Proofs
open Elaboration

private theorem separate (o : Collections.Op) : o.slot.owner ≠ "Function_extra" := by
  cases o <;> decide +kernel

public theorem description {t r} {p : Standard.Prepared t} (h : CrossTarget.Scheduled.SpecPolicy p r) :
    Standard.Denotation.Whole.PreservesDescription p.rules r := by
  intro w s l x ty v path d pub issued
  rcases h issued with ok | ⟨_, _, coll⟩
  · exact ok
  · exfalso
    generalize pub = publication at coll
    cases coll with
    | op _ _ _ o _ _ src =>
      cases src with
      | spec _ _ key =>
        rw [Scope.key, path] at key
        exact separate o (Option.some.inj (congrArg List.head? key.symm))

end Silmaril.Logic.Lem.Library.Whole.Proofs
