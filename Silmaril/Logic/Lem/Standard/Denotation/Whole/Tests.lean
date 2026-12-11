module

import all Silmaril.Logic.Lem.Standard.Denotation.Whole.Read
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Examples
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Silmaril.Logic.Lem.Standard.Denotation.Whole.Read
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
meta import Lean.Util.CollectAxioms

/-! # One joint assignment for a linked datatype and two library specifications -/

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.Tests
open Core Elaboration CrossTarget.Scheduled Library.Structural
open scoped Shallow
set_option maxRecDepth 60000

private def base := lem_files% ["maybe.lem" => "type maybe 'a = Nothing | Just of 'a"]
private def more := lem_files% [
  "num.lem" => "val natAdd : nat -> nat -> nat",
  "function_extra.lem" => "open import Maybe Num
val THE : forall 'a. ('a -> bool) -> maybe 'a"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
-- Check the incoming scalar slot after a datatype installation.
private def arith := base.append (lem_files% ["num.lem" =>
  "import Maybe
val natAdd : nat -> nat -> nat
let copy = natAdd
assert chosen : match true with true -> true | false -> false end"])
private def readArithmetic (isa : Bool) : Bool :=
  let link := arith.standard (target isa) (by cases isa <;> decide +kernel)
  let p := link.prepared
  let r := (Reconstruction.Whole.Datatypes.reader p).atTypes p.types
  let reader := Reconstruction.Expression.Read.Combined.Guarded.reader p (valueReader p (fresh_at _)) 32
  let full := reader.union r.install
  (r.files? link.development.files rfl rfl).isNone && (full.files? link.development.files rfl rfl).isSome

private theorem read_after_datatype (isa : Bool) : readArithmetic isa := by cases isa <;> lem_rfl

-- The same source-tagged subtree and ordered dictionaries must work
-- in every candidate, including after the subsequent inline replacement.
section
open Classes.Reconstruction.Whole.Examples

private theorem readsProbe (isa : Bool) :
    let a := (probe isa).val
    (valueReader (project isa).prepared (fresh_at _) 32 a.rules a.types a.install).isSome := by
  cases isa <;> lem_rfl

private theorem qualifiedProbe (isa : Bool) (policy : Development.InstallPolicy) C
    (N : (Development.linked (link isa).development policy C).Model) :
    qualifiedMeaning (link isa).classes (checked isa).2.installation (N.val.reduct (probe isa).val.suffix.hom) :=
  site_admitted _ (probe isa).property _ ((qualified_iff policy _).mpr (Classes.Reconstruction.Whole.Examples.exact isa)) C N

-- A structured formal requires the shared lexical reader. Keep the
-- profile's realization obligations explicit when the model varies.
private theorem pairedProbe (isa : Bool) (policy : Development.InstallPolicy) C
    (N : (Development.linked (link isa).development policy C).Model) :
    qualifiedMeaningWith (link isa).classes (Classes.Reconstruction.Whole.Lexical.profile (project isa).prepared)
      (structured isa).2.installation (N.val.reduct (paired isa).val.suffix.hom) :=
  site_admitted _ (paired isa).property _ ((qualifiedWith_iff policy _).mpr (structured isa).2.matches) C N

end

noncomputable section
private def prepared (isa : Bool) := Shallow.success (Standard.linkFiles (target isa) base.val
  (profile := mathematical (target isa))) (by cases isa <;> lem_rfl)
private def first (isa : Bool) := Linked.mk (prepared isa).val.1 ⟨base.val, base.property, (prepared isa).val.2⟩
private abbrev b (isa : Bool) := (first isa).development
private def next (isa : Bool) := (Shallow.success (buildWith (first isa).prepared.rules.target (b isa).exports
  (b isa).world (Hooks.forward (first isa).prepared.hooks (b isa).files.extension) more.val.length more.val)
    (by cases isa <;> lem_rfl)).val
private def linked (isa : Bool) :=
  Linked.mk (first isa).prepared ⟨_, (base.append more).property, (b isa).append (next isa)⟩

private theorem started (isa : Bool) :
    Standard.linkSources (target isa) _ (profile := mathematical (target isa)) = .ok (first isa) :=
  linkSources_of_files base.property (prepared isa).property

private theorem resumed (isa : Bool) : Standard.linkAfter (first isa) _ = .ok (linked isa) := by
  have h := more.resume_ok (first isa) (by cases isa <;> lem_rfl)
  exact h.trans (by cases isa <;> lem_rfl)

private abbrev d (isa : Bool) := CrossTarget.Spine.standard (linked isa)
private def num (isa : Bool) := (sites (next isa).files).head (by cases isa <;> decide +kernel)
private def theSite (isa : Bool) := (sites (next isa).files).getLast (by cases isa <;> decide +kernel)
attribute [local irreducible] first next

open Reconstruction.Whole (Covered covered_iff)
private abbrev plan (isa : Bool) := (first isa).prepared.groups

private theorem readsTHE (isa : Bool) :
    let site : Site (d isa).world := theSite isa
    (specificationReader (first isa).prepared (fresh_at _) 512 site.rules site.types site.install).isSome := by
  cases isa <;> lem_rfl

private theorem theCovered (isa : Bool) :
    Covered (description (plan isa)) (theSite isa).install.extension (theSite isa).scope
      (theSite isa).decl (theSite isa).pub := by
  let a := theSite isa
  have pub : a.pub = Description.publication := by cases isa <;> lem_rfl
  have sc : a.scope.path = ["Function_extra"] := by cases isa <;> lem_rfl
  have last : (linked isa).development.files.jobs.getLast? = some a.job := by cases isa <;> lem_rfl
  have job := List.mem_of_getLast? last
  have form : (a.decl.val matches .spec _ none _) = true := by cases isa <;> lem_rfl
  have eq : ∃ l x ty, a.decl = ⟨l, .spec x none ty⟩ := by
    generalize a.decl = item at form ⊢
    obtain ⟨l, node⟩ := item
    dsimp only at form
    split at form
    · exact ⟨_, _, _, rfl⟩
    · cases form
  obtain ⟨l, x, ty, hd⟩ := eq
  rw [Site.job, hd, pub] at job
  obtain ⟨spec, layout⟩ := (linked isa).descriptionAt job sc
  apply description_covered _ (hd.symm ▸ spec) sc pub layout
  cases isa <;> lem_rfl

private abbrev key : Key := ["Num", "natAdd"]
private abbrev op : Library.Adapter.Symbol := .scalar (.arithmetic .nat .add)
private def readSpec (isa : Bool) :=
  (Library.Adapter.checkSpec (num isa).scope.visible (num isa).scope.path 512 (num isa).decl).toOption.get
    (by cases isa <;> lem_rfl)
private def exportOp (isa : Bool) := (Classes.Link.qualified? (d isa).world key ⟨op.scheme, []⟩).get
  (by cases isa <;> lem_rfl)

private theorem storedAdd (isa : Bool) :
    Stored (d isa).world key (s := op.scheme)
      (op.body.map ((libraryImports (first isa).prepared).comp (d isa).development.files.extension.hom)) := by
  let _ := Library.Scalar.types (first isa).prepared.types
  have eq : (libraryImports (first isa).prepared).comp (d isa).development.files.extension.hom =
      (libraryHere (first isa).prepared (b isa).files.extension.rules_eq (b isa).files.extension.types_eq).hom.comp
        (next isa).files.extension.hom := by
    rw [libraryAlong_hom (first isa).prepared (b isa).files.extension]
    cases isa <;> lem_rfl
  erw [eq]
  let a := ((d isa).world.bodyAt key).get (by cases isa <;> lem_rfl)
  exact ⟨a, (Option.some_get _).symm, by cases isa <;> lem_rfl⟩

private def add (isa : Bool) : Catalogue (d isa) key where
  site := num isa
  job := by
    have eq : (sites (d isa).development.files)[1]? = some (num isa) := by cases isa <;> lem_rfl
    exact List.mem_of_getElem? eq
  published := by cases isa <;> decide +kernel
  op := op
  spec := by
    have h : (readSpec isa).val = op := by cases isa <;> lem_rfl
    exact h ▸ (readSpec isa).2
  key := rfl
  incoming := libraryImports (first isa).prepared
  sym := (exportOp isa).val
  found := (exportOp isa).2
  saved := storedAdd isa

private theorem numCovered (isa : Bool) :
    Covered wrappers (num isa).install.extension (num isa).scope (num isa).decl (num isa).pub :=
  wrapper_covered (add isa) (by cases isa <;> lem_rfl)

open Reconstruction.Whole (ChainReady BatchTree build_ready_iff)
private abbrev ext (isa : Bool) : Reconstruction.Whole.Contract := wrappers.union (description (plan isa))
private def external (isa : Bool) : Meaning (ext isa) := wrapperMeaning.union (descriptionMeaning (plan isa))

private theorem valid (isa : Bool) : Meaning.Valid (external isa) Development.freshReference :=
  Meaning.Valid.union (wrapper_valid _) (description_valid (fresh_at _))

private def profile (isa : Bool) : Reconstruction.Whole.Profile :=
  ⟨Reconstruction.Whole.Profile.ordinary.forms,
    Reconstruction.Whole.Contract.union (Reconstruction.Whole.Datatypes.contract (plan isa)) (ext isa)⟩

private def meanings (isa : Bool) : Meaning (profile isa).install :=
  Meaning.union (datatypeMeaning (plan isa)) (external isa)

-- Retain the datatype reader's certificate for every continuation
-- while checking candidate-model laws on the same chosen trees.
private def certificates (isa : Bool) : Reconstruction.Whole.Alignment (profile isa) :=
  ⟨Reconstruction.Whole.Alignment.ordinary.code, Reconstruction.Whole.Alignment.ordinary.ok,
    fun {_ _} {f} {s d p} x => ∀ h : Reconstruction.Whole.Datatypes.contract (plan isa) f s d p x.plan,
      Reconstruction.Whole.Datatypes.law (plan isa) ⟨x.plan, h, x.trees⟩⟩

private def alignment (isa : Bool) :=
  withInputLaw (certificates isa) (meanings isa) Development.freshReference

private def supports (isa : Bool) (a : Site (d isa).world) : Prop :=
  ∃ x : Reconstruction.Whole.Installation (profile isa).install a.install.extension a.scope a.decl a.pub,
    (alignment isa).install x

private theorem library (isa : Bool) (a : Site (d isa).world)
    (h : Covered (ext isa) a.install.extension a.scope a.decl a.pub)
    (spec : (a.decl.val matches .spec ..) = true) : supports isa a := by
  obtain ⟨u⟩ := (covered_iff _).mp h
  have disjoint : ¬ Reconstruction.Whole.Datatypes.contract (plan isa) a.install.extension a.scope a.decl a.pub u.plan := by
    rintro ⟨_, e, _⟩
    rw [e] at spec
    cases spec
  exact ⟨⟨u.plan, .inr u.authorized, u.trees⟩, fun h => (disjoint h).elim,
    (union_iff _).mpr ⟨fun h => (disjoint h).elim, fun _ => valid isa _⟩⟩

private theorem libraries (isa : Bool) : supports isa (num isa) ∧ supports isa (theSite isa) := by
  obtain ⟨p, hp, typed⟩ := numCovered isa
  obtain ⟨q, hq, trees⟩ := theCovered isa
  exact ⟨library isa _ ⟨p, .inl hp, typed⟩ (by cases isa <;> lem_rfl),
    library isa _ ⟨q, .inr hq, trees⟩ (by cases isa <;> lem_rfl)⟩

private def maybe (isa : Bool) := (sites (d isa).development.files).head (by cases isa <;> decide +kernel)
private theorem schedule (isa : Bool) :
    sites (d isa).development.files = [maybe isa, num isa, theSite isa] := by cases isa <;> lem_rfl

private theorem named (isa : Bool) {ds} (a : Datatype.Adapter.Assigned (plan isa) (maybe isa).scope ds) :
    namedConstructors (maybe isa).before (maybe isa).after a := by
  have ordinary : (plan isa).indexed = [] := by cases isa <;> lem_rfl
  have size : (plan isa).families.all (fun f => f.schema.header.lengths == 0) := by cases isa <;> lem_rfl
  have free : (maybe isa).before.lookup = fun _ => none := by cases isa <;> lem_rfl
  have noDefs : (Development.Target.hol.equations (maybe isa).install.extension).map Prod.fst = [] := by
    cases isa <;> lem_rfl
  have empty (k) := no_body (maybe isa).install.extension (congrFun free k) (by rw [noDefs]; simp)
  cases a with
  | nested a => exact fun _ => ⟨congrFun free _, empty _⟩
  | indexed a =>
    have ok := a.allocated
    rw [ordinary] at ok
    cases ok
  | regular a =>
    refine ⟨?_, fun _ _ _ _ => ⟨congrFun free _, empty _⟩⟩
    rw [a.same]
    exact beq_iff_eq.mp (List.all_eq_true.mp size a.family a.allocated)

private theorem constructors (isa : Bool) : supports isa (maybe isa) := by
  let a := maybe isa
  let r := Reconstruction.Whole.Datatypes.reader (first isa).prepared
  have ok : (r.install a.rules a.install).isSome := by cases isa <;> lem_rfl
  obtain ⟨x, cert⟩ := ((r.install a.rules a.install).get ok).down
  have issued : Development.installs a.install.extension = true := by cases isa <;> lem_rfl
  have law := named_datatype x cert issued (fun _ b _ _ => named isa b)
  exact ⟨⟨x.plan, .inl x.authorized, x.trees⟩, fun _ => cert,
    (union_iff _).mpr ⟨fun _ => law, fun _ => valid isa _⟩⟩

private theorem ready (isa : Bool) :
    ChainReady (alignment isa) (Reconstruction.eraseFiles (d isa).development.files) := by
  apply (ready_installations_iff (by cases isa <;> lem_rfl)).mpr
  rw [schedule]
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact constructors isa
  rcases List.mem_cons.mp ha with rfl | ha
  · exact (libraries isa).1
  obtain rfl := List.mem_singleton.mp ha
  exact (libraries isa).2

private theorem exactSource (isa : Bool) :
    ∃ x : BatchTree (profile isa) (d isa).policy.target (d isa).source.inputs (Reconstruction.eraseBuild (d isa).development), x.Matches (alignment isa) :=
  (build_ready_iff (d isa).development).mp (ready isa)

private theorem justified (isa : Bool) :
    Justified (certificates isa) (meanings isa) (d isa).development Development.freshReference := by
  obtain ⟨x, h⟩ := exactSource isa
  exact matched x h

open Development.Target VerifiedTargets
private abbrev start (isa : Bool) := World.start (first isa).prepared.rules (first isa).prepared.types
private abbrev initialSlot (isa : Bool) := libraryImports (first isa).prepared _ (catalogueSlot op)

-- Change only the initial addition symbol. Even the Maybe constructors
-- in the prefix are reconstructed under the same installation policy.
private def input (isa good : Bool) : Interpretation (start isa).frag :=
  letI := (start isa).types
  let value : (δ : TyEnv op.scheme.arity) → Val δ op.scheme.body := fun _ => if good then Nat.add else Nat.sub
  letI := Classical.propDecidable
  ⟨_, fun s c => if h : s = op.scheme ∧ HEq c (initialSlot isa) then h.1.symm ▸ value
    else (start isa).runtime s c⟩

private theorem slot (isa good : Bool) :
    (input isa good).terms _ (initialSlot isa) = (fun _ : TyEnv 0 => if good then Nat.add else Nat.sub) := by
  unfold input
  dsimp only
  rw [dite_eq_left (show op.scheme = op.scheme ∧ HEq (initialSlot isa) (initialSlot isa) from ⟨rfl, HEq.rfl⟩)]
  rfl

private def choices (isa : Bool) : Development.Contract (start isa).frag := ⟨Set.range (input isa), ∅⟩
private abbrev P := @Development.freshReference
private theorem oldTypes (isa : Bool) : ∀ M ∈ (choices isa).admitted, (start isa).types = M.types :=
  fun _ ⟨⟨_, eq⟩, _⟩ => congrArg Interpretation.types eq

private def SpecifiesTHE (isa : Bool) (N : Interpretation (next isa).world.frag) : Prop :=
  ∃ old, (findGroup (plan isa) Maybe.schema).map Subtype.val = some old ∧
    ∃ (h : (Maybe.group old).Realizes N.types) (c : (next isa).world.frag.Const descriptionScheme),
      (next isa).world.lookup Description.key = some ⟨_, c⟩ ∧
      ∀ (δ : TyEnv 1) (p : (δ 0).carrier → Bool) x,
        N.terms _ c δ p = Maybe.pack h (fun _ => δ 0) (some x) ↔ p x = true ∧ ∀ y, p y = true → x = y

private theorem uniqueWitness (isa : Bool) (N : (Development.linked (d isa).development P (choices isa)).Model) :
    SpecifiesTHE isa N.val := by
  have ha : theSite isa ∈ sites (d isa).development.files := by rw [schedule]; exact .tail _ (.tail _ (.head _))
  obtain ⟨old, layout, h, c, hc, eq⟩ := description_at _ ha (fresh_at _) (theCovered isa) _ N
  refine ⟨old, layout, h, c, hc, fun δ p y => ?_⟩
  change N.val.terms _ c = Description.meaning h at eq
  rw [eq]
  exact Description.spec h δ p y

private theorem readsAdd (isa good : Bool) (N : (Development.linked (d isa).development P (choices isa)).Model)
    (old : N.val.reduct (d isa).development.files.extension.hom = input isa good) :
    (Clause.catalogue (add isa)).holds N.val ↔ good = true := by
  refine ((add isa).holds_iff P (choices isa) N).trans ?_
  change HEq ((N.val.reduct (d isa).development.files.extension.hom).terms _ (initialSlot isa))
    (fun _ : TyEnv 0 => Nat.add) ↔ _
  rw [old, slot]
  cases good
  · refine iff_of_false ?_ Bool.false_ne_true
    intro h
    have no := congrArg (fun f : TyEnv 0 → Nat → Nat → Nat => f Fin.elim0 2 1) (eq_of_heq h)
    cases no
  · exact iff_of_true HEq.rfl rfl

-- Both choices pass the carrier test, but the full pin cannot
-- realize both of them. Its obstruction is the preceding table.
private theorem pinFails (isa : Bool) :
    ¬ Function.Bijective (Development.inclusion Development.pinned (d isa).development.files.extension
      (choices isa)).reduct := by
  have installed : Development.installs (d isa).development.files.extension = true := by cases isa <;> lem_rfl
  intro bij
  rcases (Development.pinned_bijective_iff _ _).mp bij with no | one
  · rw [installed] at no; cases no
  have same (good : Bool) : input isa good = Development.runtime (start isa) :=
    one ⟨⟨good, rfl⟩, fun _ h => h.elim⟩
  have conflict := congrArg (fun N : Interpretation (start isa).frag =>
    (show Nat from N.terms _ (initialSlot isa) Fin.elim0 (2 : Nat) (1 : Nat))) ((same true).trans (same false).symm)
  rw [slot, slot] at conflict
  cases conflict

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c)

private def Result (isa good : Bool) : Prop :=
  let e := (d isa).development.files.extension
  ∃ X : B.Mod (c.sig (d isa).world.frag),
    let N : Interpretation (d isa).world.frag := c.mod _ X
    E.Solves e X ∧ permitted P e (choices isa) (N.reduct (includeImports e)) ∧
      N.reduct e.hom = input isa good ∧ SpecifiesTHE isa N ∧ ((Clause.catalogue (add isa)).holds N ↔ good = true) ∧
      ∀ k (r : Clause (d isa) k), r.laws N → r.holds N

private theorem result (expands : c.ModelExpansive) (isa good : Bool) : Result E isa good := by
  let e := (d isa).development.files.extension
  let M : (Development.Signature.mk (start isa) (choices isa)).Model :=
    ⟨input isa good, ⟨good, rfl⟩, fun _ h => h.elim⟩
  obtain ⟨I, ⟨ok, old, X, solves, same, _⟩, _⟩ :=
    (justified isa).joint E expands (choices isa) (Development.fresh_bijective e _ (oldTypes isa)) M
  let N : Interpretation (d isa).world.frag := c.mod _ X
  have permit : permitted P e (choices isa) (N.reduct (includeImports e)) := same.symm ▸ ok
  have eq : restore e I = N := same ▸ (E.solves_iff e X).mp solves
  have earlier : N.reduct e.hom = input isa good := eq ▸ old
  let Y : (Development.linked (d isa).development P (choices isa)).Model :=
    ⟨N, (E.admitted_iff P e (choices isa) X).mpr ⟨solves, permit⟩⟩
  exact ⟨X, solves, permit, earlier, uniqueWitness isa Y, readsAdd isa good Y earlier,
    (Justified.target E (d isa) (justified isa) _ X solves permit).2⟩

private theorem hol4Case (V : HOL4.FromLem.Family.Supply) (good : Bool) : Result (hol4 V) false good :=
  result _ (HOL4.FromLem.Family.lower_modelExpansive V) false good

private theorem isabelleCase (good : Bool) : Result isabelle true good :=
  result _ ToIsabelle.modelExpansive true good

end

run_elab do
  for name in [``libraryAlong_hom, ``input_iff, ``pinned_input_iff, ``union_iff, ``Meaning.Valid.union,
      ``site_inputs, ``site_iff, ``site_admitted, ``ready_installations_iff, ``aligned, ``matched, ``no_body,
      ``fresh_at, ``pinned_at, ``opaque_value, ``named_datatype, ``pinned_datatype,
      ``description_covered, ``description_valid, ``description_at, ``wrapper_covered, ``wrapper_valid,
      ``unionReader, ``specificationReader, ``readsTHE, ``qualified_iff, ``qualifiedReader,
      ``specifications_not_qualified, ``valueReader, ``read_after_datatype, ``readsProbe, ``qualifiedProbe, ``qualifiedWith_iff, ``pairedProbe,
      ``assignment, ``fresh_assignment, ``Justified.joint, ``Justified.target, ``started, ``resumed,
      ``exactSource, ``justified, ``pinFails, ``hol4Case, ``isabelleCase] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.Whole.Tests
