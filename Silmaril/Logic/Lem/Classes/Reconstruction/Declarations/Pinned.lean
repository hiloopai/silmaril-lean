module

import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
import all Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
meta import Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Defs

/-! # Both selections of the original classes3.lem

Reuse the same four source files as TargetValues. Fix the scalar
carriers directly for kernel conversion of primitive symbol equality.
The Standard run at the end uses the full prepared policy.
-/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Pinned
open Core CrossTarget
open Elaboration (World Component)
open scoped Shallow
set_option maxRecDepth 32768

private abbrev D := Library.Scalar.types .unit
private abbrev target := Adapter.TargetValues.target
private abbrev cls (t : Surface.Target) := Adapter.rules t
private abbrev lib (t : Surface.Target) := Library.Adapter.rules t .unit
private abbrev base (t : Surface.Target) := (lib t).union (cls t) rfl
private abbrev aux (t : Surface.Target) := (Elaboration.Unavailable.Inactive.rules t).union (Pattern.Linker.rules t D) rfl
private abbrev policy (t : Surface.Target) := (aux t).union (base t) rfl
private abbrev both (t : Surface.Target) : Component (base t) (policy t) D :=
  Component.right (a := aux t) (b := base t) rfl
private abbrev lhs (t : Surface.Target) : Component (lib t) (policy t) D :=
  (Component.left (a := lib t) (b := cls t) rfl).trans (both t)
private abbrev rhs (t : Surface.Target) : Component (cls t) (policy t) D :=
  (Component.right (a := lib t) (b := cls t) rfl).trans (both t)
private def hooks (t : Surface.Target) :=
  let defs := (Library.Adapter.adapter t .unit).combine (Adapter.adapter t D) rfl
  let aux := (Elaboration.Unavailable.Inactive.adapter t D).combine (Pattern.Linker.adapter t D) rfl
  let src := aux.combine defs rfl
  (Adapter.numerals (rhs t) (lhs t) rfl).orElse src.hooks

private def linked (isa : Bool) :=
  Adapter.TargetValues.files.link (policy (target isa)) D (hooks (target isa)) (by cases isa <;> lem_rfl)

private def atSite (t : Surface.Target) {w : World} (hr : w.rules = some (policy t)) (hd : w.types = D)
    {s d p} (i : Elaboration.CheckedInstallation w s d p) : Option (List (Option Nat)) :=
  let lang := Language.imported hr hd rfl (lhs t)
  let go := fun ps => Elaboration.synthGroup w ((hooks t).runGroup w hr hd) s.visible ps 512
  (read? (rhs t) hr i.extension s d p 512 lang (some go)).map Examples.slots

def summary (isa : Bool) :=
  let b := (linked isa).development
  let sites := (Scheduled.sites b.files).filter fun a => a.decl.val matches .classDef .. | .instanceDef ..
  sites.map fun a => atSite (target isa) (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
    (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install

private def expected (isa : Bool) : List (Option (List (Option Nat))) :=
  [some [], some [some 0], some [],
    if isa then some [some 0, none, none, some 1] else some [some 0, some 1, none, none]]

theorem selected (isa : Bool) : summary isa = expected isa := by cases isa <;> lem_rfl

#guard [false, true].all fun isa => Examples.observed (Adapter.TargetValues.project isa) == expected isa

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Pinned
