module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms

/-! # Full-predicate interpretations for the standard file linker -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core
open Elaboration (Scope World Publication Rules Primitives Installation)

variable {w : World} {s : Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked (environment s) w s rs rules) (plain : ¬ generates rs)

/-- On a predicate-only batch every symbol is a relation. Embed its
nonrecursive quantified Core declaration at every carrier and instance. -/
noncomputable def logicalModel {T : TypeModel} (M : @Model T w.frag) : @Model T (fragment b)
  | _, .rel i, δ => (Compile.declaration b.block i).value (Compile.model M) δ
  | _, .extra h _, _ => (plain h).elim

theorem logical_value {T : TypeModel} (M : @Model T w.frag) (i : Fin rs.length) (δ : TyEnv b.ps.length) :
    logicalModel b plain M _ (.rel i) δ = characteristic (b.block.denotes M δ) i :=
  Compile.value_eq M δ b.block i

theorem logical_interprets : Interprets b (logicalModel b plain w.runtime) :=
  ⟨logical_value b plain w.runtime, fun h => (plain h).elim⟩

theorem logical_unique {Y : @Model w.types (fragment b)} (h : Interprets b Y) :
    Y = logicalModel b plain w.runtime := by
  funext ty c δ; cases c with
  | rel i => exact (h.1 i δ).trans (logical_value b plain w.runtime i δ).symm
  | extra hg _ => exact (plain hg).elim

/-- Reference table specified by least closure of the rules, independently
of the Core syntax used for the implementation. -/
noncomputable def leastModel : @Model w.types (fragment b)
  | _, .rel i, δ => characteristic (b.block.denotes w.runtime δ) i
  | _, .extra h _, _ => (plain h).elim

theorem least_eq_logical : leastModel b plain = logicalModel b plain w.runtime :=
  logical_unique b plain ⟨fun _ _ => rfl, fun h => (plain h).elim⟩

noncomputable def logicalPackage (ha : Advertised b) : Primitives w where
  frag := fragment b
  symbolEq := symbolEq b ha
  names := lookup b
  fresh := fresh b ha
  unique := unique b
  reference := leastModel b plain
  implementation := logicalModel b plain w.runtime
  correct := (least_eq_logical b plain).symm
  abstractModel := fun [_] => logicalModel b plain w.model

variable {t : Surface.Target} {r : Rules} {d : Surface.Decl} {pub : Publication}

noncomputable def Batch.logical (g : Batch t w s d pub) (hp : (policy t).Included r)
    (hr : w.rules = some r) (h : ¬ generates g.group.members) : Installation w s d pub where
  world := w.install (logicalPackage g.group.linked h g.advertised)
  extension := .install _ _ (by simp [hr])
  justified := ⟨r, hr, hp.2.2.1 _ _ _ _ _
    ⟨w, g.group, _, rfl, g.published, g.advertised, logical_interprets _ h, rfl⟩⟩

/-- This opt-in route uses full function spaces. Generated batches still
require a complete program and validated carriers. -/
noncomputable def logicalInstall (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) (s : Scope) (d : Surface.Decl) (pub : Publication) :
    Elaboration.Check (Installation w s d pub) := do
  let ⟨g⟩ ← (checkBatch t w s d pub).map ULift.up
  if h : generates g.group.members then g.executable hp hr realize
  else return g.logical hp hr h

noncomputable def logicalHooksIn (hp : (policy t).Included r) (D : TypeModel)
    (realize : Realizer D := fun _ => none) : Elaboration.Hooks (some r) D where
  plan := plan
  install w hr hd s d pub _ :=
    if d.val matches .relations .. then some (logicalInstall (w := w) hp hr (hd.symm ▸ realize) s d pub)
    else none

noncomputable def logical (t : Surface.Target) (D : TypeModel) (realize : Realizer D := fun _ => none) :
    Elaboration.Adapter (policy t) D :=
  fun _ i => logicalHooksIn i.rules D realize

end Silmaril.Logic.Lem.Indreln.Source.Adapter
