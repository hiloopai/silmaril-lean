module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Supply
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Logical

/-! # Source checks for a noncomputable predicate interpretation -/

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core
open Elaboration (Scope World Publication Rules)

variable {t : Surface.Target} {r : Rules} {w : World} {s : Scope} {d : Surface.Decl} {pub : Publication}

/-- For predicate-only batches both routes install the same world, including
all polymorphic instances in the generic interpretation. -/
theorem Program.package_eq_logical {rs rules} {b : Linked (environment s) w s rs rules}
    (p : Program b) (ha : Advertised b) (plain : ¬ generates rs) :
    p.package ha = logicalPackage b plain ha :=
  Proofs.package_eq_logical p ha plain

/-- Pending signatures and every key in the publication are supplied,
even for polymorphic predicates over higher-order arguments. -/
theorem Batch.logical_provided (g : Batch t w s d pub) (hp : (policy t).Included r)
    (hr : w.rules = some r) (plain : ¬ generates g.group.members) :
    pub.provided s w (g.logical hp hr plain).world :=
  Proofs.logical_provided g hp hr plain

/-- Preserve every successful executable installation. If any function
is requested the two routes also agree on errors. -/
theorem logical_generated (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) {ts rs rules} (hd : d.val = .relations ts rs rules) (hg : generates rs)
    (strict : ¬ NoModes rs ∨ (install hp hr realize s d pub).isOk) :
    logicalInstall hp hr realize s d pub = install hp hr realize s d pub :=
  Proofs.logical_generated hp hr realize hd hg strict

/-- Computable certificate that the standard job compiler will install a
predicate-only batch after any checked prefix. No predicate is evaluated.
The quantified realizer is irrelevant on this path. -/
def checkPlainJob {D : TypeModel} (hp : (policy t).Included r) (ext : Elaboration.Extension (World.start r D) w)
    (s : Scope) (d : Surface.Decl) (pub : Publication) :
    Elaboration.Check (PLift (∀ (realize : Realizer D) fuel, ∃ code,
      Elaboration.compileWith fuel w (Elaboration.Hooks.forward (logicalHooksIn hp D realize) ext)
        [.install s d pub] = .ok code)) :=
  match checked : checkBatch t w s d pub with
  | .error e => .error e
  | .ok g =>
    if h : generates g.group.members then Elaboration.reject d.span "expected a predicate-only declaration"
    else .ok ⟨fun realize fuel => Proofs.plain_job hp realize ext g h checked fuel⟩

/-- At every publication, including generated requests and failures, the
executable-first route has the same result as logical installation. -/
theorem installWithFull_eq {D : TypeModel} (Q : Full D) (hp : (policy t).Included r)
    (hr : w.rules = some r) (realize : Realizer w.types) {go? : Option (Reader w s.visible)} :
    installWithFull Q hp hr realize s d pub go? = logicalInstall hp hr realize s d pub go? :=
  Proofs.installWithFull_eq Q hp hr realize

theorem Batch.withFull_eq {D : TypeModel} (Q : Full D) (hp : (policy t).Included r)
    (hr : w.rules = some r) (g : Batch t w s d pub) (h : ¬ generates g.group.members) :
    g.withFull Q hp hr h = g.logical hp hr h :=
  Proofs.withFull_eq Q hp hr g h

/-- The entire adapter agrees, including its contribution to combined hooks. -/
theorem withPredicates_some (t : Surface.Target) (D : Core.TypeModel) (realize : Realizer D) (Q : Full D) :
    withPredicates t D realize (some Q) = logical t D realize := by
  simp only [withPredicates, installWithFull_eq]; rfl

end Silmaril.Logic.Lem.Indreln.Source.Adapter
