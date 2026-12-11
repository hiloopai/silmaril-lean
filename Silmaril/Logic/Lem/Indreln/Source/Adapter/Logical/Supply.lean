module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Defs

/-! # Using a supplied interpretation of full quantification

Predicate-only groups can be linked symbolically. The parameter supplies
the full operator itself, never a finite sampling of its argument.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core
open Elaboration (Scope World Publication Rules Primitives Installation)

abbrev Full (D : TypeModel) := {Q : @Model D ⟨Compile.Quantifier⟩ // Q = @Compile.quantifierModel D}

variable {D : TypeModel} (Q : Full D)

/-- Quantification over a type parameter is independent of nominal carriers. -/
def Full.specialize (T : TypeModel) : @Model T ⟨Compile.Quantifier⟩
  | _, .all, δ => Q.val _ .all δ

theorem Full.specialize_eq (T : TypeModel) : Q.specialize T = @Compile.quantifierModel T := by
  funext _ c δ; cases c
  unfold specialize; rw [Q.property]; rfl

variable {w : World} {s : Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked (environment s) w s rs rules) (plain : ¬ generates rs)

def fullModel {T : TypeModel} (M : @Model T w.frag) : @Model T (fragment b)
  | _, .rel i, δ => (Compile.declaration b.block i).value (M.sum (Data.model.sum (Q.specialize T))) δ
  | _, .extra h _, _ => (plain h).elim

theorem fullModel_eq {T : TypeModel} (M : @Model T w.frag) :
    fullModel Q b plain M = logicalModel b plain M := by
  funext _ c δ; cases c with
  | rel i => unfold fullModel; rw [Q.specialize_eq]; rfl
  | extra h _ => exact (plain h).elim

theorem fullModel_least : fullModel Q b plain w.runtime = leastModel b plain :=
  (fullModel_eq Q b plain w.runtime).trans (least_eq_logical b plain).symm

def fullPackage (ha : Advertised b) : Primitives w where
  frag := fragment b
  symbolEq := symbolEq b ha
  names := lookup b
  fresh := fresh b ha
  unique := unique b
  reference := fullModel Q b plain w.runtime
  implementation := fullModel Q b plain w.runtime
  correct := rfl
  abstractModel := fun [_] => fullModel Q b plain w.model

theorem fullPackage_eq (ha : Advertised b) : fullPackage Q b plain ha = logicalPackage b plain ha := by
  unfold fullPackage logicalPackage
  simp only [fullModel_eq, least_eq_logical]

variable {t : Surface.Target} {r : Rules} {d : Surface.Decl} {pub : Publication}

def Batch.withFull (g : Batch t w s d pub) (hp : (policy t).Included r) (hr : w.rules = some r)
    (h : ¬ generates g.group.members) : Installation w s d pub where
  world := w.install (fullPackage Q g.group.linked h g.advertised)
  extension := .install _ _ (by simp [hr])
  justified := by rw [fullPackage_eq]; exact (g.logical hp hr h).justified

/-- Only after checking the source and its complete publication may a
plain batch fall back to the logical interpretation. -/
def installWithFull (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) (s : Scope) (d : Surface.Decl) (pub : Publication) :
    Elaboration.Check (Installation w s d pub) := do
  let ⟨g⟩ ← (checkBatch t w s d pub).map ULift.up
  match g.executable hp hr realize with
  | .ok p => return p
  | .error e =>
    if hg : generates g.group.members then throw e
    else return g.withFull Q hp hr hg

def withPredicates (t : Surface.Target) (D : TypeModel) (realize : Realizer D) :
    Option (Full D) → Elaboration.Adapter (policy t) D
  | none => adapter t D realize
  | some Q => fun _ i => {
      plan := plan
      install w hr hd s d pub _ :=
        if d.val matches .relations .. then
          some (installWithFull (w := w) Q i.rules hr (hd.symm ▸ realize) s d pub)
        else none }

end Silmaril.Logic.Lem.Indreln.Source.Adapter
