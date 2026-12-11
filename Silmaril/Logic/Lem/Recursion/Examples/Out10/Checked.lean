module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Substitution
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Capture

/-! # A checked Out10 result with an explicit negative export -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Elaboration

theorem Captures.refutes {w : World} {z : Symbols w} {x y : Name w.types}
    (h : Captures z x y) : ¬ PreservesFree z :=
  Proofs.capture h

/-- The capturing substitution is a step of the *linked* predicate. -/
theorem Site.capture_step {t} {p : Standard.Prepared t} {fs : List Surface.File}
    {b : DevelopmentWith (rules p) p.types fs} (a : Site p b)
    {z : Symbols b.world} (r : Named b.world "reduce" reduction) {x y : Name b.world.types}
    (h : Captures z x y) :
    let u := lambda z x (variableOf z y)
    r.value Fin.elim0 (applyTerm z (lambda z x (lambda z y (variableOf z x))) u) (lambda z y u) = true := by
  have step := a.beta z r x (lambda z y (variableOf z x)) _ h.2.1
  rw [h.2.2] at step
  exact step

variable {t : Surface.Target} (p : Standard.Prepared t) (fs : List Surface.File)

structure Refutation where
  development : DevelopmentWith (rules p) p.types fs
  site : Site p development

/-- Consume the unchanged inputs and return the negative result only
after checking the final namespace and both runtime channels. -/
def linkRefuted : Check (Refutation p fs) :=
  (linkFilesWith _ _ (adapter p).hooks fs).bind fun b =>
    match site? p b with
    | some a => .ok ⟨b, a⟩
    | none => reject default "no refuted Out10.eval in the completed development"

variable {p fs} (r : Refutation p fs)

theorem Refutation.absent :
    r.development.world.lookup (key "eval") = none ∧ r.development.world.familyAt (key "eval") = none := by
  simpa [World.vacant] using r.site.vacant

theorem Refutation.origin :
    InSources fs r.site.scope.path r.site.decl.val ∧ active t r.site.decl.val :=
  ⟨(r.development.install_origin r.site.job).1, (r.development.install_origin r.site.job).2.1⟩

end Silmaril.Logic.Lem.Recursion.Examples.Out10
