module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Lifetime

/-- Syntactic evidence for frozen lifetime inclusion. A local edge comes
from the shorter lifetime's declared parents. An external edge comes from
the function's lifetime constraints. -/
inductive LifetimeInclusion (L : LocalCtx) (E : ExternalCtx) : Lft → Lft → Prop where
  | refl (κ : Lft) : LifetimeInclusion L E κ κ
  | localParent {short long parents} :
      (short, parents) ∈ L → long ∈ parents → LifetimeInclusion L E short long
  | externalEdge {short long} : (short, long) ∈ E → LifetimeInclusion L E short long
  | trans {short middle long} :
      LifetimeInclusion L E short middle → LifetimeInclusion L E middle long → LifetimeInclusion L E short long

/-- Each instantiated declaration must follow from the caller's contexts. -/
def CallOutlives (L : LocalCtx) (E : ExternalCtx) (edges : ExternalCtx) : Prop :=
  ∀ edge ∈ edges, LifetimeInclusion L E edge.1 edge.2

/-- Signatures with no declared edges need no caller inclusion witnesses. -/
theorem call_outlives_nil (L : LocalCtx) (E : ExternalCtx) : CallOutlives L E [] :=
  fun _ member => nomatch member

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
