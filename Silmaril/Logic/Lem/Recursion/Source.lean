module

public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
import Silmaril.Proofs.Logic.Lem.Recursion.Installed

/-! # Recursive functions in linked Lem files -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Elaboration (DevelopmentWith Extension World)

variable {inputs : List Surface.File} {r : Elaboration.Rules} {D : Core.TypeModel}
  (b : DevelopmentWith r D inputs)

theorem standard : Standard b.world.frame :=
  let on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  ⟨b.world.dataLaw on, b.world.listsLaw on⟩

/-- Recover the rule for an installation at its exact scope and span.
Use `Build.installed` for a particular job of the checked files. -/
theorem declaredAt {s span ts bs p}
    (only : Governed r (.value (.recursive ts bs)))
    (hj : Elaboration.Installed b.world s ⟨span, .value (.recursive ts bs)⟩ p) :
    ∃ (w v : World) (f : Extension v b.world), w.rules = some r ∧ Standard w.frame ∧
      Declares r.target w s ⟨span, .value (.recursive ts bs)⟩ p f.reductFrame :=
  Proofs.declaredAt b only hj

/-- Every active group in the source, including inside nested modules,
is justified at its lexical path. No assumption about the checker's
choice of jobs or the truth of recursive equations is required. -/
theorem declaredIn {path ts bs}
    (only : Governed r (.value (.recursive ts bs)))
    (ho : Elaboration.InSources inputs path (.value (.recursive ts bs)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧ w.rules = some r ∧ Standard w.frame ∧
      Declares r.target w s ⟨span, .value (.recursive ts bs)⟩ p
        f.reductFrame :=
  Proofs.declaredIn b only ho ht

/-- Active termination directives resolve against previous declarations.
The final interpretation restricted to this point is unchanged. -/
theorem requestedIn {path ts name auto}
    (only : Governed r (.directive (.termination ts name auto)))
    (ho : Elaboration.InSources inputs path (.directive (.termination ts name auto)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧
      Requested r.target w.frame s ⟨span, .directive (.termination ts name auto)⟩ p
        f.reductFrame :=
  Proofs.requestedIn b only ho ht

variable {t : Surface.Target} (b : DevelopmentWith (policy t) D inputs)

theorem declared {path ts bs}
    (ho : Elaboration.InSources inputs path (.value (.recursive ts bs)))
    (ht : Elaboration.selected t ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧ w.rules = some (policy t) ∧ Standard w.frame ∧
      Declares t w s ⟨span, .value (.recursive ts bs)⟩ p
        f.reductFrame :=
  declaredIn b ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩ ho ht

theorem requested {path ts name auto}
    (ho : Elaboration.InSources inputs path (.directive (.termination ts name auto)))
    (ht : Elaboration.selected t ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧
      Requested t w.frame s ⟨span, .directive (.termination ts name auto)⟩ p
        f.reductFrame :=
  requestedIn b ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩ ho ht

end Silmaril.Logic.Lem.Recursion.Source
