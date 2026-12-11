module

public import Silmaril.Logic.Lem.Scheduling.Thms
public import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Proofs.Logic.Lem.Scheduling.Standard

/-! # Scheduling in the standard Lem source client -/

public section
namespace Silmaril.Logic.Lem.Standard
open Elaboration Elaboration.Scheduling
open Indreln.Source.Adapter (Layouts)
open Surface (File)
variable {t : Surface.Target} {xs ys order : List File}

/-- The actual checking order, including the tie-breaker, follows from a successful run. -/
theorem linkFiles_schedule {full rr profile} {d : Σ p : Prepared t, DevelopmentWith p.rules p.types xs}
    (ok : Standard.linkFiles t xs full rr profile = .ok d) : Schedule [] xs d.2.order :=
  Scheduling.Proofs.standard_order ok

theorem linkSources_schedule {full rr profile} {ss} {d : Linked t ss} (ok : Standard.linkSources t ss full rr profile = .ok d) :
    Schedule [] d.source.inputs d.development.order :=
  Scheduling.Proofs.sources_order ok

/-- Carrier allocation is a separate obligation. After valid preparation
a schedulable batch can fail only at a file or final availability check. -/
theorem linkFiles_classify {plan : Prepared t} (s : Schedule [] xs order)
    (hp : Standard.prepare t xs = .ok plan) (hv : plan.rules.validTypes)
    (ht : t = .hol ∨ t = .isabelle) :
    match Standard.linkFiles t xs with
    | .ok b => b.2.order = order
    | .error err => LinkError t [] (World.start plan.rules plan.types) plan.hooks order err :=
  Scheduling.Proofs.standard_classify s hp hv ht

/-- Distinct module names make the machine width independent of file order. -/
theorem wordSize_perm (names : (xs.map moduleName).Nodup) (p : xs.Perm ys) :
    wordSize xs = wordSize ys := Scheduling.Proofs.wordSize_perm names p

/-- The witness pass sees the same lexical prefixes in the same checking order. -/
theorem layouts_eq_of_schedule (s : Schedule [] xs order) (s' : Schedule [] ys order) :
    Layouts.prepare t xs = Layouts.prepare t ys :=
  Scheduling.Proofs.layouts_eq s s'

/-- The common schedule determines the complete preparation result. -/
theorem prepare_eq_of_schedule (s : Schedule [] xs order) (s' : Schedule [] ys order)
    (witnesses : Layouts.prepare t xs = Layouts.prepare t ys := layouts_eq_of_schedule s s') :
    Standard.prepare t xs = Standard.prepare t ys :=
  Scheduling.Proofs.prepare_eq s s' witnesses

/-- Equality includes the carrier plan, global symbols, jobs, claims and
runtime, even for policies with overlapping instances. -/
theorem linkFiles_eq_of_schedule (s : Schedule [] xs order) (s' : Schedule [] ys order)
    (witnesses : Layouts.prepare t xs = Layouts.prepare t ys := layouts_eq_of_schedule s s') :
    Standard.linkFiles t xs = (Standard.linkFiles t ys).map
      (fun d => ⟨d.1, Build.reindex (s.perm.trans s'.perm.symm) d.2⟩) :=
  Scheduling.Proofs.standard_eq s s' witnesses (s.perm.trans s'.perm.symm)

end Silmaril.Logic.Lem.Standard
