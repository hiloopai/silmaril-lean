module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Whole.Installation

/-! # Matching the written numeric operands of actual Standard installations -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (World Scope Publication Extension bindingRhs Job CheckedInstallation)
open Reconstruction.Whole (Contract Plan Installation Covered covered_iff)
variable {t : Surface.Target} {T : Core.TypeModel} {s : Scope}
  {w v : World} {d : Surface.Decl} {p : Publication} {f : Extension w v}

/-- The numeric rules imply a matching source installation. The
assumptions concern neither proposed trees nor their denotation. -/
theorem of_rule (f : Extension w v) (h : Rule t T w.frame s d p v.frame) :
    Ready t T f s d p :=
  Proofs.ready f h

theorem Ready.covered (h : Ready t T f s d p) : Covered (contract t T) f s d p :=
  (covered_iff f).mpr ⟨h.choose⟩

/-- Retain the chosen trees and equations in any containing contract. -/
theorem Ready.includeIn {C : Contract} (h : Ready t T f s d p)
    (allows : ∀ q, contract t T f s d p q → C f s d p q) :
    ∃ a : Installation C f s d p, Matches t T a := by
  obtain ⟨a, ha⟩ := h
  exact ⟨⟨a.plan, allows _ a.authorized, a.trees⟩, ha⟩

theorem of_standard (a : Standard.Prepared t) (f : Extension w v)
    (h : a.rules.declaration w.frame s d p v.frame ∨ ∃ cs, a.rules.declarationStep w.frame s d p v.frame cs)
    (mark : site d p) : Ready t a.types f s d p :=
  of_rule f (Proofs.standard a h mark)

theorem of_authorized (a : Standard.Prepared t) (f : Extension w v) (hr : w.rules = some a.rules)
    (h : Reconstruction.Authorized w v s d p) (mark : site d p) : Ready t a.types f s d p := by
  obtain ⟨_, reg, h⟩ := h
  cases Option.some.inj (reg.symm.trans hr)
  exact of_standard a f (h.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩) mark

/-- The preceding world, chosen extension, and suffix to the final
runtime come from the checked link. Export visibility is unnecessary. -/
theorem linked {ss} (a : Standard.Linked t ss) (job : Job.install s d p ∈ a.development.files.jobs)
    (mark : site d p) :
    ∃ (w : World) (i : CheckedInstallation w s d p) (_ : Extension i.world a.development.world),
      Ready t a.prepared.types i.extension s d p := by
  obtain ⟨prior, i, tail, _⟩ := a.development.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans a.development.files.extension.rules_eq
  exact ⟨prior, i, tail, of_authorized a.prepared i.extension hr i.justified mark⟩

/-- No installation can cover a binding by dropping assignments, or
inhabit an impossible promise by asserting a vacuous equation. -/
theorem contract_domain {l ts b x rhs sig} {plan : Plan ⟨l, .value (.plain ts b)⟩}
    (h : contract t T f s ⟨l, .value (.plain ts b)⟩ p plan)
    (shape : bindingRhs b = some (x, rhs)) (pending : s.pendingFamilies.lookup x.val = some sig) :
    Populated sig ∧ (plan (0 : Fin 1)).Index = {ν // Satisfies sig.scheme.ranges ν} :=
  Proofs.domain h.choose_spec shape pending

theorem impossible {l ts b x rhs sig} (shape : bindingRhs b = some (x, rhs))
    (pending : s.pendingFamilies.lookup x.val = some sig) (empty : ¬ Populated sig) :
    ¬ Covered (contract t T) f s ⟨l, .value (.plain ts b)⟩ p := by
  rintro ⟨_, h, _⟩; exact empty (contract_domain h shape pending).1

end Silmaril.Logic.Lem.Numeric.Source.Whole
