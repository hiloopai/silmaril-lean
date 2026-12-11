module

public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Defs

/-! # Constructor payloads at a specialized Lem type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Generated
open Core Datatype
variable {I : TypeModel} {n : Nat} (b : Adapter.Branch I n) (δ : TyEnv n)

/-- Move between the specialized pattern and the declared constructor at its payload types. -/
theorem self_carrier : Val δ b.self = Val (b.params δ) (b.header.self b.sizes b.index) :=
  b.focus.self_carrier δ

abbrev payloadType := (b.group.payload b.sizes b.index b.tag).subst b.args

/-- Retain the declared arity when specializing. A product supplied as
a single argument remains one field. -/
def pack (xs : Curried.Args (b.params δ) b.fields) : Val δ (payloadType b) :=
  cast (congrArg HOL.Pointed.carrier ((b.group.payload b.sizes b.index b.tag).denote_subst b.args δ)).symm
    (Payload.encode (b.params δ) b.fields xs)

end Silmaril.Logic.Lem.Pattern.Generated
