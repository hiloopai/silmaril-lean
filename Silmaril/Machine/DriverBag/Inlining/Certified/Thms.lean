module

public import Silmaril.Machine.DriverBag.Inlining.Certified.Defs
import Silmaril.Proofs.Machine.DriverBag.Inlining.Certified.Sound

public section

namespace Silmaril.Machine.DriverBag

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports Actions Residual : Signature.{0, 0}} {Group World Event Private A : Type}
variable {provider : ActionProvider Actions Residual Group World Event}

/-- Both branches use the same linked environment. Every completed return agrees
on the ordered trace, typed result and final world. -/
theorem ActionProvider.inlineProgram_runs (plan : provider.Plan) {p : Program (LinkedImports Actions Residual) A}
    {w log a final} : (provider.inlineProgram plan p).Runs provider.link w log a final ↔
      p.Runs provider.link w log a final :=
  InliningProofs.inline_runs plan

/-- Progress agrees for all admitted provider returns and their continuations. -/
theorem ActionProvider.inlineProgram_total (plan : provider.Plan) {p : Program (LinkedImports Actions Residual) A}
    {w} : (provider.inlineProgram plan p).Total provider.link w ↔ p.Total provider.link w :=
  InliningProofs.inline_total plan

/-- Exact return preservation for the bag relation includes the private poststate. -/
theorem ActionProvider.Inlines.returns {source target : ProgramBag Exports (LinkedImports Actions Residual) Private}
    {plan : provider.Plan} (h : provider.Inlines source plan target) {q s log result final} :
    target.Returns provider.link q s log result final ↔ source.Returns provider.link q s log result final :=
  h ▸ provider.inlineProgram_runs plan

/-- Exact progress preservation for the bag relation. -/
theorem ActionProvider.Inlines.total {source target : ProgramBag Exports (LinkedImports Actions Residual) Private}
    {plan : provider.Plan} (h : provider.Inlines source plan target) {q s} :
    (target.behavior provider.link).total q s ↔ (source.behavior provider.link).total q s :=
  h ▸ provider.inlineProgram_total plan

/-- Use with `Contract.Correct.of_refines` to transport an independent client contract. -/
theorem ActionProvider.Inlines.refines {source target : ProgramBag Exports (LinkedImports Actions Residual) Private}
    {plan : provider.Plan} (h : provider.Inlines source plan target) :
    Refines (target.behavior provider.link) (source.behavior provider.link) Eq :=
  InliningProofs.inline_refines h

/-- The meet selects exactly the groups selected by both inlining plans. -/
theorem ActionProvider.Plan.mem_inf {left right : provider.Plan} {g : Group} :
    g ∈ (left ⊓ right).val ↔ g ∈ left.val ∧ g ∈ right.val := Iff.rfl

/-- The join selects exactly the groups selected by either inlining plan. -/
theorem ActionProvider.Plan.mem_sup {left right : provider.Plan} {g : Group} :
    g ∈ (left ⊔ right).val ↔ g ∈ left.val ∨ g ∈ right.val := Iff.rfl

/-- At a fixed installation, composing the substitutions implements their join.
Inserted residual code is outside the selection domain of either pass. -/
theorem ActionProvider.inline_sup (left right : provider.Plan)
    (source : ProgramBag Exports (LinkedImports Actions Residual) Private) :
    provider.inline right (provider.inline left source) = provider.inline (left ⊔ right) source :=
  InliningProofs.inline_sup left right source

/-- Two successive rewrites at the same installation realize their join from the original bag. -/
theorem ActionProvider.Inlines.trans {source mid target : ProgramBag Exports (LinkedImports Actions Residual) Private}
    {left right : provider.Plan} (first : provider.Inlines source left mid)
    (second : provider.Inlines mid right target) : provider.Inlines source (left ⊔ right) target :=
  Eq.trans (Eq.trans second (congrArg (provider.inline right) first)) (provider.inline_sup left right source)

end Silmaril.Machine.DriverBag
