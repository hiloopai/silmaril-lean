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

/-- Leibniz equality on a whole argument tuple. It is used only when
checking a child against its required arguments. -/
def Full.test {D} (Q : Full D) {α : Type} (x y : α) : Bool :=
  Q.val _ .all (fun _ => ⟨α → Bool, fun _ => false⟩) (fun f => f x == f y)

private theorem separates {α : Type} (x y : α) :
    (∀ f : α → Bool, (f x == f y) = true) ↔ x = y := by
  classical
  simp only [beq_iff_eq]
  exact ⟨fun h => by simpa using (h (fun z => decide (x = z))).symm, fun h f => congrArg f h⟩

theorem Full.test_iff {D} (Q : Full D) {α : Type} (x y : α) : Q.test x y = true ↔ x = y := by
  classical
  unfold test; rw [Q.property]
  exact decide_eq_true_iff.trans (separates x y)

@[instance_reducible] def Full.eqArgs {D} (Q : Full D) {n m} (σ : Signature n m) (T : TypeModel) (δ : TyEnv n) :
    Generation.EqualArgs T σ δ :=
  fun _ x y => decidable_of_iff (Q.test x y = true) (Q.test_iff x y)

/-- Checking recurses on the finite witness tree. With no function
request there is no search to certify. Predicates use full quantification. -/
def Program.checkers (Q : Full w.types) (C : Carriers b w.types) (no : NoModes rs) : Program b where
  strategy := .quantified Q no
  eqs := Q.eqArgs b.sig
  carriers _ := C
  level _ := 0
  ready i j := (j.cast (no i)).elim0
  total _ i j := (j.cast (no i)).elim0

variable {t : Surface.Target} {r : Rules} {d : Surface.Decl} {pub : Publication}

noncomputable def Batch.logical (g : Batch t w s d pub) (hp : (policy t).Included r)
    (hr : w.rules = some r) (h : ¬ generates g.group.members) : Installation w s d pub where
  world := w.install (logicalPackage g.group.linked h g.advertised)
  extension := .install _ _ (by simp [hr])
  justified := ⟨r, hr, hp.2.2.1 _ _ _ _ _
    ⟨w, g.group, _, rfl, g.published, g.advertised, logical_interprets _ h, rfl⟩⟩

/-- Retain every executable success and every search-mode diagnostic.
The symbolic fallback requires the complete, checked witness family. -/
def Batch.generated (g : Batch t w s d pub) (Q : Full w.types) (hp : (policy t).Included r)
    (hr : w.rules = some r) (realize : Realizer w.types) : Elaboration.Check (Installation w s d pub) :=
  match g.executable hp hr realize with
  | .ok i => .ok i
  | .error e =>
    if no : NoModes g.group.members then
      match realize g.group.linked with
      | none => Elaboration.reject d.span "unrealized generated value carriers"
      | some C => .ok (installation hp hr g.group g.advertised g.published (.checkers _ Q C no))
    else .error e

/-- This opt-in route uses full function spaces. Generated batches still
require a complete program and validated carriers. -/
noncomputable def logicalInstall (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) (s : Scope) (d : Surface.Decl) (pub : Publication)
    (go? : Option (Reader w s.visible) := none) :
    Elaboration.Check (Installation w s d pub) := do
  let ⟨g⟩ ← (checkBatch t w s d pub go?).map ULift.up
  if h : generates g.group.members then g.generated ⟨Compile.quantifierModel, rfl⟩ hp hr realize
  else return g.logical hp hr h

theorem logicalInstall_preserved (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) {g : Batch t w s d pub} (checked : checkBatch t w s d pub = .ok g)
    (go : Reader w s.visible) :
    logicalInstall hp hr realize s d pub (some go) = logicalInstall hp hr realize s d pub := by
  unfold logicalInstall
  rw [checkBatch_preserved checked go, checked]

noncomputable def logicalHooksIn (hp : (policy t).Included r) (D : TypeModel)
    (realize : Realizer D := fun _ => none) : Elaboration.Hooks (some r) D where
  plan := plan
  install w hr hd s d pub go :=
    if d.val matches .relations .. then some (logicalInstall (w := w) hp hr (hd.symm ▸ realize) s d pub (some go))
    else none

noncomputable def logical (t : Surface.Target) (D : TypeModel) (realize : Realizer D := fun _ => none) :
    Elaboration.Adapter (policy t) D :=
  fun _ i => logicalHooksIn i.rules D realize

end Silmaril.Logic.Lem.Indreln.Source.Adapter
