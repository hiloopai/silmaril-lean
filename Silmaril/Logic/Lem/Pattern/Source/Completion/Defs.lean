module

public import Silmaril.Logic.Lem.Pattern.Source.Read
public import Silmaril.Logic.Lem.Pattern.Partial.Function.Defs

/-! # Permission for reading completed pattern rows -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Completion
open Core Linker Elaboration Reconstruction.Expression

/-- Each kind of patterned expression needs its own rule in the
containing policy. In particular none of these rules authorizes a let. -/
def Allowed (P : Profile) (host : Rules) : Surface.ExprNode → Prop
  | .cases (some _) _ => ∃ base, (Partial.rules P base).Included host
  | .cases none _ => ∃ base, (Partial.Function.rules P base).Included host
  | .lambda .. => ∃ base, (Partial.Parameter.rules P base).Included host
  | _ => False

variable {w : World} {P : Profile} {r : Rules} {ps : List String}
  {obs : @Observations w.types} {R : @Resolver w.types obs _ w.runtime ps.length}

def ready (P : Profile) (r : Rules) : Condition (Form R) w.frag :=
  fun {q _ _} _ _ => Allowed P r q.node

/-- A caller may decline at any source node, even when the policy
supports a completion. No default grant is inferred from the term. -/
abbrev Permit (P : Profile) (r : Rules) := (e : Surface.ExprNode) → Option (PLift (Allowed P r e))

def parameter {base} (h : (Partial.Parameter.rules P base).Included r) : Permit P r
  | .lambda .. => some ⟨base, h⟩
  | _ => none

def rows {a b c} (u : (Partial.rules P a).Included r) (v : (Partial.Parameter.rules P b).Included r)
    (f : (Partial.Function.rules P c).Included r) : Permit P r
  | .cases (some _) _ => some ⟨a, u⟩
  | .cases none _ => some ⟨c, f⟩
  | e => parameter v e

end Silmaril.Logic.Lem.Pattern.Source.Completion
