module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

inductive RendersFragment (heap : Heap) (quoted : Bool) : Lists.Value → Except Error FormatFragment → Prop where
  | base {value out} : usesRenderPlan value = false → RendersFormat quoted value out →
      RendersFragment heap quoted value (out.map FormatFragment.piece)
  | plan {value pieces} : usesRenderPlan value = true →
      AggregateRuns heap .repr aggregateRenderWork [.visit aggregateRenderDepth [] value] [] (.ok pieces) →
      RendersFragment heap quoted value (.ok (.aggregate pieces))
  | fault {value error} : usesRenderPlan value = true →
      AggregateRuns heap .repr aggregateRenderWork [.visit aggregateRenderDepth [] value] [] (.error error) →
      RendersFragment heap quoted value (.error (aggregateFieldError quoted error))

/-- The size and quote-input checks are observations of a complete scan, never
of an intermediate field. The byte bound uses the logical concatenation. -/
inductive PacksFragments (fragments : List FormatFragment) : Except Error Lists.Value → Prop where
  | work : aggregateRenderWork < (fragments.map FormatFragment.quoteCharge).sum →
      PacksFragments fragments (.error .renderWorkLimit)
  | oversized : (fragments.map FormatFragment.quoteCharge).sum ≤ aggregateRenderWork →
      sequenceSizeLimit < (fragments.flatMap FormatFragment.contents).length →
      PacksFragments fragments (.error (.sequenceSizeLimit (fragments.flatMap FormatFragment.contents).length))
  | fit : (fragments.map FormatFragment.quoteCharge).sum ≤ aggregateRenderWork →
      (fragments.flatMap FormatFragment.contents).length ≤ sequenceSizeLimit →
      PacksFragments fragments (.ok (Lists.Value.ofStringBytes (fragments.flatMap FormatFragment.contents).toArray))

end Silmaril.Languages.Starlark.Functions.Builtins
