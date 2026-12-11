module

import all Silmaril.Logic.Lem.Standard.Denotation.Whole.Read
import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
meta import Silmaril.Logic.Lem.Standard.Denotation.Whole.Read
meta import Lean.Util.CollectAxioms

/-! # Tracking specification inputs under larger Lem policies -/

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.ComponentTests
open Core Elaboration CrossTarget.Scheduled Library.Structural
open Reconstruction.Whole
open scoped Shallow
set_option maxRecDepth 60000

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def numbers := lem_files% [
  "num.lem" => "val natAdd : nat -> nat -> nat",
  "use.lem" => "import Num
let copy = Num.natAdd"]

private def prepared (isa : Bool) := (numbers.standard (target isa) (by cases isa <;> lem_rfl)).prepared
private def dual (isa : Bool) := (prepared isa).rules.union (prepared isa).rules rfl
private def part (isa rhs : Bool) : Component (prepared isa).rules (dual isa) (prepared isa).types :=
  if rhs then .right rfl else .left rfl

private def link (isa rhs : Bool) := numbers.link _ _ ((prepared isa).adapter _ (part isa rhs))
  (by cases isa <;> cases rhs <;> lem_rfl)

-- Both components supply identical reference operations. The scalar
-- comparator crosses a carrier transport, so run it in execution.
private def accepted (isa installed selected : Bool) : Bool :=
  let b := (link isa installed).development
  let p := prepared isa
  let check := Reconstruction.Whole.Bundle.ofInstall (wrapperReaderWith p (part isa selected) Development.freshReference)
  let r := ((Reconstruction.Whole.Reader.ordinary _).atTypes p.types).union check.install
  (r.files? b.files rfl rfl).isSome

#guard [true, false].all fun isa => [true, false].all fun side =>
  accepted isa side side && !(accepted isa side (!side))

noncomputable section

private abbrev op : Library.Adapter.Symbol := .scalar (.arithmetic .nat .add)
private def num (isa rhs : Bool) := (link isa rhs).development
private def site (isa rhs : Bool) := (sites (num isa rhs).files).attach.head
  (by cases isa <;> cases rhs <;> decide +kernel)

private abbrev atNum (isa rhs : Bool) := (site isa rhs).val
attribute [local irreducible] num prepared site

private def inputs (isa rhs selected : Bool) (a : Site (num isa rhs).world) :=
  letI := Library.Scalar.types (prepared isa).types
  (libraryHereWith (prepared isa) (part isa selected)
    (a.through.rules_eq.symm.trans (num isa rhs).files.extension.rules_eq)
    (a.through.types_eq.symm.trans (num isa rhs).files.extension.types_eq)).hom

-- Recover the saved template directly, independently of the comparator.
private def spec (isa rhs : Bool) :=
  (Library.Adapter.checkSpec (atNum isa rhs).scope.visible (atNum isa rhs).scope.path 512 (atNum isa rhs).decl).toOption.get
    (by cases isa <;> cases rhs <;> lem_rfl)

private def sym (isa rhs : Bool) :=
  (Classes.Link.qualified? (atNum isa rhs).after op.key ⟨op.scheme, []⟩).get (by cases isa <;> cases rhs <;> lem_rfl)

private def wrapper (isa rhs : Bool) :
    Wrapper (atNum isa rhs).install.extension (atNum isa rhs).scope (atNum isa rhs).decl (atNum isa rhs).pub where
  op := op
  spec := by
    have eq : (spec isa rhs).val = op := by cases isa <;> cases rhs <;> lem_rfl
    exact eq ▸ (spec isa rhs).property
  published := by cases isa <;> cases rhs <;> lem_rfl
  old := by cases isa <;> cases rhs <;> lem_rfl
  imports := inputs isa rhs rhs (atNum isa rhs)
  sym := (sym isa rhs).val
  found := (sym isa rhs).property
  syntaxEq := by
    let saved := ((atNum isa rhs).after.bodyAt op.key).get (by cases isa <;> cases rhs <;> lem_rfl)
    exact ⟨saved, (Option.some_get _).symm, by cases isa <;> cases rhs <;> lem_rfl⟩

private def original (isa rhs : Bool) :=
  let p := prepared isa
  letI := Library.Scalar.types p.types
  (libraryHereWith (w := World.start (dual isa) p.types) p (part isa rhs) rfl rfl).hom _ (catalogueSlot op)

private theorem readsInput (isa rhs : Bool) (P : Development.InstallPolicy) C
    (N : (Development.linked (num isa rhs) P C).Model) :
    ∃ c, (num isa rhs).world.lookup ["Num", "natAdd"] = some ⟨op.scheme, c⟩ ∧
      N.val.terms _ c = (N.val.reduct (num isa rhs).files.extension.hom).terms _ (original isa rhs) := by
  have h := Wrapper.linked (b := num isa rhs) (prepared isa) (part isa rhs) rfl rfl
    _ (site isa rhs).property (wrapper isa rhs) rfl C N
  exact ⟨_, h⟩

private theorem separated {D E : TypeModel} (h : D = E) {a r : Rules} {sc} (i : Component a r D)
    (x : (a.basis E).frag.Const sc) :
    letI := E
    let w := World.start (r.union r rfl) D
    let f (j : Component r (r.union r rfl) D) := (includeThrough (w.includes rfl h) (h ▸ (i.trans j).primitives)).hom sc x
    f (.left rfl) ≠ f (.right rfl) := by
  cases h
  dsimp only
  intro eq
  cases Sum.inr.inj eq

private theorem distinct (isa : Bool) : original isa false ≠ original isa true := by
  let p := prepared isa
  let _ := Library.Scalar.types p.types
  exact separated p.scalars.eq_types.symm (p.scalarPart p.expressionPart)
    ((Library.Adapter.ownBasis (target isa) p.types).hom _ (catalogueSlot op))

private theorem distinctHere (isa rhs : Bool) (a : Site (num isa rhs).world) (ha : a ∈ sites (num isa rhs).files) :
    inputs isa rhs rhs a _ (catalogueSlot op) ≠ inputs isa rhs (!rhs) a _ (catalogueSlot op) := by
  have no : original isa rhs ≠ original isa (!rhs) := by
    cases rhs
    · exact distinct isa
    · exact (distinct isa).symm
  obtain ⟨pre, _⟩ := site_cut (num isa rhs) ha
  have carries (sel : Bool) : inputs isa rhs sel a _ (catalogueSlot op) = pre.hom _ (original isa sel) := by
    let _ := Library.Scalar.types (prepared isa).types
    unfold inputs
    erw [libraryHereWith_along (prepared isa) (part isa sel) rfl rfl pre]
    rfl
  rw [carries, carries]
  exact (pre.injective _).ne no

private def savedAt (isa rhs sel : Bool) (a : Site (num isa rhs).world) :=
  Stored a.after op.key (s := op.scheme) (op.body.map ((inputs isa rhs sel a).comp a.install.extension.hom))

private theorem wrongCopy (isa rhs : Bool) : ¬ savedAt isa rhs (!rhs) (atNum isa rhs) := by
  intro h
  exact distinctHere isa rhs (atNum isa rhs) (site isa rhs).property
    (((wrapper isa rhs).slot_iff (inputs isa rhs (!rhs) (atNum isa rhs))).mp h)

open Library.Collections in
private theorem layered (p : Prepared .hol) (arb : Ordered.Arbitrary) :
    PreservesDescription p.rules ((Library.Lists.Unfoldr.rules .hol).union (Ordered.policy p arb) rfl) :=
  (PreservesDescription.collections (Ordered.supply p arb) p.rules).trans (.unfoldr _)

private def files := lem_files% [
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "function_extra.lem" => "open import Maybe
val THE : forall 'a. ('a -> bool) -> maybe 'a",
  "use.lem" => "import Function_extra
let selected = Function_extra.THE (fun b -> b)"]

private def plan (isa : Bool) := (Shallow.success (Standard.prepare (target isa) files.val
  (profile := mathematical (target isa))) (by cases isa <;> lem_rfl)).val

private def inc (isa : Bool) := Bundle.nominalComponent (plan isa) (fun _ => true)
private def extended (isa : Bool) := files.link _ _ ((plan isa).adapter _ (inc isa)) (by cases isa <;> lem_rfl)
private def b (isa : Bool) := (extended isa).development

private theorem back (isa : Bool) : PreservesDescription (plan isa).rules (Bundle.nominalRules (plan isa) (fun _ => true)) :=
  fun w s _ _ _ v _ => Supplement.nominal (plan isa).groups (fun _ => true) w s _ _ v rfl

private def reader (isa : Bool) :=
  let p := plan isa
  let B := Bundle.ofInstall (specificationReaderWith p (inc isa) (back isa) (fresh_at _))
  let H := B.withHeaders p (Supplement.nominal p.groups (fun _ => true))
  Bundle.readerWith p (inc isa) H 32

private theorem wholeLink (isa : Bool) :
    ((reader isa).files? (b isa).files rfl rfl).isSome := by cases isa <;> lem_rfl

private def theSite (isa : Bool) := (sites (b isa).files).attach.getLast (by cases isa <;> decide +kernel)

private def certificate {t r fs} (p : Prepared t) (hr : PreservesDescription p.rules r)
    (d : DevelopmentWith r p.types fs) (a : Site d.world) :=
  descriptionReaderWith p hr (fresh_at _)
    (a.through.rules_eq.symm.trans d.files.extension.rules_eq)
    (a.through.types_eq.symm.trans d.files.extension.types_eq) a.install

private theorem ok (isa : Bool) :
    (certificate (plan isa) (back isa) (b isa) (theSite isa).val).isSome := by cases isa <;> lem_rfl

private theorem holds {t r fs} (p : Prepared t) (hr : PreservesDescription p.rules r)
    (d : DevelopmentWith r p.types fs) (a : Site d.world) (ha : a ∈ sites d.files)
    (read : (certificate p hr d a).isSome) C (N : (Development.linked d Development.freshReference C).Model) :
    Description.AtPlan p.groups (interpreted d.world N.val) := by
  obtain ⟨x, _⟩ := ((certificate p hr d a).get read).down
  exact description_at (b := d) a ha (fresh_at _) ((Reconstruction.Whole.covered_iff _).mpr ⟨x⟩) C N

private theorem nonempty {t reg w fs} (d : Build t reg w fs) :
    Nonempty (Development.linked d Development.freshReference (Development.fixed w)).Model := by
  let M : (Development.Signature.mk w (Development.fixed w)).Model :=
    ⟨Development.runtime w, rfl, fun _ h => h.elim⟩
  have types : ∀ m ∈ (Development.fixed w).admitted, w.types = m.types :=
    fun _ h => congrArg Interpretation.types h.1.symm
  obtain ⟨N, _⟩ := (Development.fresh_bijective d.files.extension _ types).2 M
  exact ⟨N⟩

attribute [local irreducible] b plan

private theorem uniqueDescription (isa : Bool) C (N : (Development.linked (b isa) Development.freshReference C).Model) :
    Description.AtPlan (plan isa).groups (interpreted (b isa).world N.val) :=
  holds (plan isa) (back isa) (b isa) (theSite isa).val (theSite isa).property (ok isa) C N

private abbrev start (isa : Bool) := World.start (Bundle.nominalRules (plan isa) (fun _ => true)) (plan isa).types
private theorem realized (isa : Bool) :
    ∃ N : (Development.linked (b isa) Development.freshReference (Development.fixed (start isa))).Model,
      Description.AtPlan (plan isa).groups (interpreted (b isa).world N.val) :=
  (nonempty (b isa)).elim fun N => ⟨N, uniqueDescription isa _ N⟩
end

run_elab do
  for name in [``libraryHereWith_along, ``libraryHereWith_basis, ``Wrapper.slot_iff, ``Wrapper.linked,
      ``readWrapper?, ``specificationReaderWith, ``readsInput, ``wrongCopy, ``layered,
      ``ok, ``wholeLink, ``uniqueDescription, ``realized] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.Whole.ComponentTests
