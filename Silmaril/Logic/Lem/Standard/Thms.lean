module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Thms
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Thms
public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Thms
public import Silmaril.Logic.Lem.Library.Basic.Thms
public import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
public import Silmaril.Logic.Lem.Library.Lists.Thms
public import Silmaril.Logic.Lem.Library.Structural.Thms
public import Silmaril.Logic.Lem.Library.Word.Correspondence
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Thms
public import Silmaril.Logic.Lem.Recursion.Source
public import Silmaril.Logic.Lem.Sugar.Adapter.Thms
public import Silmaril.Logic.Lem.Development.Continuation.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances

import Silmaril.Proofs.Logic.Lem.Standard.Declarations
import Silmaril.Proofs.Logic.Lem.Standard.Expressions
import Silmaril.Proofs.Logic.Lem.Standard.Unavailable

/-! # Recover dedicated source rules and transfer named results to the prover institutions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard

section
open Elaboration

private theorem absorb {α : Type} (app : Bool) (x y : Option α) :
    ((if app then x <|> y else x) <|> y) = (x <|> y) := by
  cases app <;> cases x <;> cases y <;> rfl

theorem earlyApplications_runGroup {r D} (a : Hooks r D) (w : World) (hr : w.rules = r) (hd : w.types = D) :
    (earlyApplications a).runGroup w hr hd = a.runGroup w hr hd := by
  funext ns ps go ls Γ δ e hint group
  exact absorb (e.val matches .app ..) (a.expressionGroup w hr hd ns ps go ls Γ δ e hint group)
    ((a.runExpression w hr hd).withoutGroup ns ps go ls Γ δ e hint group)

/-- Equality of the complete expression dispatch, for every recursive
callback and grouping hint, including a committed rejection. -/
theorem earlyApplications_order {r D} (i a b : Hooks r D) (w : World) (hr : w.rules = r) (hd : w.types = D) :
    (i.orElse ((earlyApplications a).orElse b)).runGroup w hr hd = (i.orElse (a.orElse b)).runGroup w hr hd := by
  funext ns ps go ls Γ δ e hint group
  simp only [Hooks.runGroup_orElse, earlyApplications_runGroup]

end

variable {t : Surface.Target} {ss : Elaboration.Sources}

open Elaboration in
/-- Outside the dedicated library and PPC catalogues, a plain type-only
publication without an empty directive must come from an adjacent inactive
body or foreign representation in the same source block. Separation excludes both runtime channels
throughout the link. Use the identity extension for the final world. -/
theorem Linked.inactiveSpec (b : Linked t ss) {s d x ascii sig prior}
    (job : Job.install s d (Unavailable.specPub x ascii sig) ∈ b.development.files.jobs)
    (ordinary : s.path ∉ (["BitwiseCompatibility"] :: Library.Adapter.libraryOwners.map fun n => [n]))
    (checked : b.development.separated) (ext : Extension prior b.development.world) :
    prior.lookup (s.key x) = none ∧ prior.familyAt (s.key x) = none ∧
    ∃ n ty, d.val = .spec n ascii ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
    ∃ f ∈ b.source.inputs, ∃ owner, moduleName f = some owner ∧ s.sourceFile = some f ∧
      BlockIn [owner] f.decls s.path s.block ∧
      ∃ pre rest, s.block = pre ++ d :: rest ∧ s.remaining = d :: rest ∧
        Unavailable.Inactive.Origin t x ascii rest :=
  Proofs.inactiveSpec b job ordinary checked ext

/-- Full-space semantics for predicates and witness checkers.
Search functions still need executable implementations. -/
noncomputable def Prepared.logicalHooks (p : Prepared t) :=
  (p.adapterWith (Indreln.Source.Adapter.logical t p.types p.realizer)).hooks

/-- These inversion laws cover both direct and premise-based jobs.
Use them with the individual adapters' whole-file soundness theorems. -/
theorem Prepared.ownsRelations (p : Prepared t) : Indreln.Source.Adapter.OwnsRelations p.rules :=
  Proofs.relations p

theorem Prepared.governsRecursion (p : Prepared t) (ts bs) :
    Recursion.Source.Governed p.rules (.value (.recursive ts bs)) :=
  Proofs.recursion p ts bs

theorem Prepared.governsClass (p : Prepared t) (flag x arg ms) :
    Classes.Adapter.Governed p.rules (.classDef flag x arg ms) :=
  Proofs.classDef p flag x arg ms

theorem Prepared.governsInstance (p : Prepared t) (flag q c arg ds) :
    Classes.Adapter.Governed p.rules (.instanceDef flag q c arg ds) :=
  Proofs.instanceDef p flag q c arg ds

/-- Sets, quantification, comprehensions and do blocks must use the collection
rules. Ordinary list literals have more than one lowering. -/
theorem Prepared.governsSugar (p : Prepared t) : Sugar.Adapter.Governed p.sugar p.rules :=
  Proofs.sugar p

/-- At these nodes only the pattern component can supply a step. -/
theorem Prepared.governsPatterns (p : Prepared t) {e} (he : Pattern.Linker.needsStep e) :
    Pattern.Linker.GovernedExpr p.patterns p.rules e :=
  Proofs.patterns p he

/-- An actual lowering of a case or a non-simple binder retains the original
first-match derivation and lowerings for every child in the final frame. -/
theorem Prepared.patternOrigin (p : Prepared t) {v : Elaboration.World} {ns ps ls Γ e a code}
    (hr : v.rules = some p.rules) (he : Pattern.Linker.needsStep e)
    (h : Elaboration.Lowers v ns ps ls Γ e a code) :
    Pattern.Linker.Origin p.patterns v ns ps ls Γ e a code :=
  Pattern.Linker.origin_in h hr (p.governsPatterns he) he

/-- An immediately interpreted specification has an exact library meaning.
Pending specifications alone do not establish this equation. -/
theorem Linked.external (d : Linked t ss) {s l x ascii ty} {e : Library.Adapter.Symbol}
    (job : Elaboration.Job.install s ⟨l, .spec x ascii ty⟩ e.publication ∈ d.development.files.jobs)
    (owner : s.key e.name = e.key) :
    (∃ w, Library.Adapter.Origin t w s ⟨l, .spec x ascii ty⟩ e) ∧
      e.Realized d.prepared.types d.development.world.frame :=
  Library.Adapter.installedSymbol d.development (Proofs.spec _ owner) job owner

open Library.Structural.Description in
/-- Retain the exact prepared Maybe layout for reasoning about constructor applications. -/
theorem Linked.descriptionAt (d : Linked t ss) {s l x ty}
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ publication ∈ d.development.files.jobs)
    (scope : s.path = ["Function_extra"]) :
    Specifies s (.spec x none ty) ∧ AtPlan d.prepared.groups d.development.world.frame :=
  Proofs.descriptionAt d job scope

open Library.Structural.Description in
/-- The checked THE specification denotes unique description in the
allocated Maybe variant at every assignment in the final world. -/
theorem Linked.description (d : Linked t ss) {s l x ty}
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ publication ∈ d.development.files.jobs)
    (scope : s.path = ["Function_extra"]) :
    Specifies s (.spec x none ty) ∧ Realized d.development.world.frame :=
  Proofs.description d job scope

open Library.Structural in
/-- The named export returns the unique witness in the allocated Maybe variant. -/
abbrev DescriptionEquation {d : Linked t ss} {old path}
    (h : (Maybe.group old).Realizes d.prepared.types)
    (u : Shallow.Value d.development path descriptionScheme) : Prop :=
  ∀ δ, u.apply δ = Description.meaning h δ

open Library.Structural in
/-- The same layout and equation work at every assignment. A public spelling
may be an alias as long as it resolves to the installed symbol. -/
theorem Linked.description_value (d : Linked t ss) {s l x ty path}
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ Description.publication ∈ d.development.files.jobs)
    (scope : s.path = ["Function_extra"]) (u : Shallow.Value d.development path descriptionScheme)
    (canonical : u.key = Description.key) :
    ∃ (old : List Core.TypeCtor) (h : (Maybe.group old).Realizes d.prepared.types),
      DescriptionEquation h u :=
  Proofs.descriptionValue d job scope u canonical

/-- The prepared codec and off-domain choices determine the entire
mathematical catalogue. Use this with `Linked.collection`. -/
theorem Prepared.collections_eq (p : Prepared t) {m} (given : p.collections? = some m) :
    p.collections = p.carriers.mathematical t p.results? (partialChoices t (m.off p.types)) := by
  unfold Prepared.collections
  simp only [given, Option.bind_some, (m.supply p.types p.carriers p.results?).property]
  exact p.carriers.supplement_mathematical _ _ _

theorem Prepared.collections_none (p : Prepared t) (absent : p.collections? = none) :
    p.collections = p.carriers.executable t p.results? := by
  simp [Prepared.collections, absent]

theorem Prepared.collections_preserves (p : Prepared t) {o f}
    (found : p.carriers.executable t p.results? o = some f) : p.collections o = some f :=
  Library.Collections.Supply.supplement_preserves _ _ found

/-- Supplying a completion cannot authorize an uninterpreted operation. -/
theorem Prepared.collections_foreign (p : Prepared t) {m o} (given : p.collections? = some m)
    (foreign : o.needs t = .foreign) : p.collections o = none := by
  rw [p.collections_eq given, p.carriers.foreign_eq _ _ _ foreign]
  simp [partialChoices, foreign]

/-- Exclude competing installations of structural equality. This also
lets clients check a policy extended with disjoint declarations. -/
theorem Prepared.governsStructural (p : Prepared t) {s l x ascii ty} (scope : s.path = ["Basic_classes"]) :
    Library.Basic.Governed p.rules s ⟨l, .spec x ascii ty⟩ Library.Basic.structuralSite :=
  Proofs.basic p scope

/-- Structural equality in the final world characterizes Lean equality
at every pointed carrier, including function spaces. -/
theorem Linked.structural (d : Linked t ss) {s l x ascii ty}
    (job : Elaboration.Job.install s ⟨l, .spec x ascii ty⟩ Library.Basic.structuralSite ∈ d.development.files.jobs)
    (scope : s.path = ["Basic_classes"]) :
    Library.Basic.Specifies s .structural (.spec x ascii ty) ∧
      Library.Basic.Op.structural.Realized d.development.world.frame :=
  (Library.Basic.installed d.development (d.prepared.governsStructural scope) job).2

/-- A supplemented policy may delegate just this numeric site to Standard. -/
theorem Prepared.numberIn (a : Prepared t) {r fs s l x ty e}
    (b : Elaboration.DevelopmentWith r a.types fs)
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ b.files.jobs)
    (found : a.numbers.lookup (s.key x.val) = some e)
    (only : ∀ w v,
      (r.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, r.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs) →
      (a.rules.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, a.rules.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs)) :
    Library.Numbers.Specifies a.numbers s e (.spec x none ty) ∧ e.Realized b.world.frame :=
  Proofs.numberIn a b job found only

/-- A published number operation denotes its selected catalogue value even
after other imports. The catalogue keys exclude all competing installations. -/
theorem Linked.number (d : Linked t ss) {s l x ty e}
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ d.development.files.jobs)
    (found : d.prepared.numbers.lookup (s.key x.val) = some e) :
    Library.Numbers.Specifies d.prepared.numbers s e (.spec x none ty) ∧
      e.Realized d.development.world.frame :=
  d.prepared.numberIn d.development job found (fun _ _ h => h)

/-- At a word catalogue key, any specification publishing the symbol
must be governed by the selected word rules, even on a disabled target. -/
theorem Prepared.wordSpec (a : Prepared t) {w v s l x ty} {e : Library.Word.Symbol}
    (key : s.key x.val = e.key)
    (h : a.rules.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs) :
    Library.Word.Declaration a.backend (wordProfile a.size) a.types w s ⟨l, .spec x none ty⟩ e.publication v :=
  Proofs.wordSpec a key h

/-- Recover an enabled word binding in a combined development when
the additional rules delegate this particular site to Standard. -/
theorem Prepared.wordIn (a : Prepared t) {r fs s l x ty e}
    (b : Elaboration.DevelopmentWith r a.types fs)
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ b.files.jobs)
    (found : Library.Word.find? t (s.key x.val) = some e)
    (only : ∀ w v,
      (r.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, r.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs) →
      (a.rules.declaration w s ⟨l, .spec x none ty⟩ e.publication v ∨
        ∃ cs, a.rules.declarationStep w s ⟨l, .spec x none ty⟩ e.publication v cs)) :
    Library.Word.Origin t s e (.spec x none ty) ∧
      e.Realized a.backend (wordProfile a.size) a.types b.world.frame :=
  Proofs.wordIn a b job found only

/-- The enabled word primitive retains its target-specific interpretation
at every type assignment. -/
theorem Linked.word (d : Linked t ss) {s l x ty e}
    (job : Elaboration.Job.install s ⟨l, .spec x none ty⟩ e.publication ∈ d.development.files.jobs)
    (found : Library.Word.find? t (s.key x.val) = some e) :
    Library.Word.Origin t s e (.spec x none ty) ∧
      e.Realized d.prepared.backend (wordProfile d.prepared.size) d.prepared.types d.development.world.frame :=
  d.prepared.wordIn d.development job found (fun _ _ h => h)

/-- Recover the dedicated collection rule without requiring the file
to have been linked under the Standard policy alone. -/
theorem Prepared.collectionSpec (a : Prepared t) {s l x ascii ty} {o : Library.Collections.Op}
    (key : s.key x.val = o.slot.key)
    {w v} (h : a.rules.declaration w s ⟨l, .spec x ascii ty⟩ o.publication v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .spec x ascii ty⟩ o.publication v cs) :
    Library.Collections.Declaration a.collections t w s ⟨l, .spec x ascii ty⟩ o.publication v :=
  Proofs.collectionSpec a key h

/-- The exact qualified collection profile and supplied function survive
later imports. Apply `Library.Collections.Realized.shallow` to a dictionary. -/
theorem Linked.collection (d : Linked t ss) {s l x ascii ty} {o : Library.Collections.Op}
    (job : Elaboration.Job.install s ⟨l, .spec x ascii ty⟩ o.publication ∈ d.development.files.jobs)
    (key : s.key x.val = o.slot.key) :
    ∃ info f, Library.Collections.Origin t s info o (.spec x ascii ty) ∧
      d.prepared.collections o = some f ∧ Library.Collections.Realized o f d.development.world.frame :=
  Proofs.collection d job key

/-- Recover an ordinary datatype rule on either declaration channel in a combined policy. -/
theorem Prepared.datatypeDecl (a : Prepared t) {w s l ds pub v}
    (h : a.rules.declaration w s ⟨l, .types ds⟩ pub v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .types ds⟩ pub v cs)
    (localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares s.path x c)
    (localWord : s.path = ["Machine_word"] → ∀ x, ds = [x] → Library.Word.opaque? (wordProfile a.size) x = none) :
    Datatype.Adapter.Declaration a.groups w s ⟨l, .types ds⟩ pub v :=
  Proofs.datatypeDecl a h localType localWord

/-- Except for the special Num and Machine_word opaque heads, every source group allocates
its declared types and exports its constructors. The tail extension transports
the equations to the final runtime, including all sizes of a family. -/
theorem Linked.datatypes (d : Linked t ss) {k ds}
    (src : Elaboration.InSources d.source.inputs k (.types ds))
    (localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares k x c)
    (localWord : k = ["Machine_word"] → ∀ x, ds = [x] → Library.Word.opaque? (wordProfile d.prepared.size) x = none) :
    Datatype.Adapter.Declared d.prepared.groups d.development.world k ds :=
  Proofs.types d src localType localWord

/-- Retain the precise promise and frame transition of a numeric specification. -/
theorem Prepared.familySpec (a : Prepared t) {w s l x ascii ty p v}
    (h : a.rules.declaration w s ⟨l, .spec x ascii ty⟩ p v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .spec x ascii ty⟩ p v cs)
    (site : p.pendingFamily.isSome) :
    Numeric.Adapter.Declaration t a.types w s (.spec x ascii ty) p v ∨
      Numeric.Adapter.Constrained.Declaration t a.types w s (.spec x ascii ty) p v :=
  Proofs.familySpec a h site

/-- Project the numeric body rule at the actual preceding and succeeding frames. -/
theorem Prepared.familyBinding (a : Prepared t) {w s l ts b p v}
    (h : a.rules.declaration w s ⟨l, .value (.plain ts b)⟩ p v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .value (.plain ts b)⟩ p v cs)
    (site : p.families ≠ []) :
    Numeric.Adapter.Declaration t a.types w s (.value (.plain ts b)) p v ∨
      Numeric.Adapter.Constrained.Declaration t a.types w s (.value (.plain ts b)) p v :=
  Proofs.familyBinding a h site

/-- The defining namespace, ordered parameters, written ranges and symbolic
body determine the family profile, even after shadowing or re-export. -/
theorem Linked.numericSpec (d : Linked t ss) {k ns ty}
    (spec : d.development.familySpec k = some (ns, ty)) (plain : Classes.Source.predicates ty = []) :
    ∃ (sig : Numeric.Source.Signature) (f : Numeric.Family d.development.world.frag),
      Numeric.Source.SpecifiesIn ns ty sig ∧ d.development.world.familyAt k = some f ∧ sig.profile = f.profile :=
  Proofs.numericSpec d spec plain

open Numeric.Adapter.Constrained in
/-- For a specified class-qualified family the final profile includes
the dictionary arrows. The signature checks each original constraint. -/
theorem Linked.qualifiedNumericSpec (d : Linked t ss) {k ns ty}
    (spec : d.development.familySpec k = some (ns, ty)) (needs : Classes.Source.predicates ty ≠ []) :
    ∃ (w : Elaboration.World) (i : Site w) (q : Signature) (f : Numeric.Family d.development.world.frag),
      q.Specifies ns (i.lookup ns) ty ∧ d.development.world.familyAt k = some f ∧ q.lower.profile = f.profile :=
  Proofs.qualifiedNumericSpec d spec needs

open Numeric.Adapter Elaboration in
/-- Characterize explicit imports through any public spelling in terms
of the written source ranges. Both dictionary guards follow the resolved key. -/
theorem Linked.specialize_source (d : Linked t ss) {k ns ty path}
    (spec : d.development.familySpec k = some (ns, ty)) (plain : Classes.Source.predicates ty = [])
    (key : (publicNames d.development.exports).Resolves (components path) k) :
    let i := Constrained.site d.prepared.classes d.prepared.qualifiedPart (w := d.development.world)
      d.development.files.extension.rules_eq
    ∃ sig, Numeric.Source.SpecifiesIn ns ty sig ∧
      ∀ (env : String → Nat) (tys : String → Core.Ty 0) a,
        (∃ u, d.specialize path (sig.params.sizes.map env) (sig.params.types.map tys) a = .ok u) ↔
          i.table.lookup k = none ∧ Constrained.marked (publicNames d.development.exports) k = false ∧
          (∀ c ∈ (ty.quant.getD ⟨[], [], []⟩).ranges, Numeric.Source.rangeHolds env c) ∧
          a = (sig.scheme.body.erase (fun j => env (sig.params.sizes.get j))).subst
            (fun j => tys (sig.params.types.get j)) := by
  obtain ⟨sig, _, formed, found, eq⟩ := d.numericSpec spec plain
  refine ⟨sig, formed, fun env tys a => ?_⟩
  exact (standard_specialize_at d key found).trans (by rw [← eq, instanceType_source formed])

/-- All admitted instances still denote the same symbolic source body.
A symbolic body can use either ordinary or dictionary-passing translation. -/
theorem Linked.numeric (d : Linked t ss) {s l ts b p}
    (job : Elaboration.Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ d.development.files.jobs)
    (family : p.families ≠ []) :
    ∃ x rhs, Elaboration.bindingRhs b = some (x, rhs) ∧ p.families = [x.val] ∧
      ((∃ before, Numeric.Adapter.Defines d.prepared.types before s x.val rhs d.development.world.frame) ∨
       ∃ w i, Numeric.Adapter.Constrained.Defines (w := w) d.prepared.types i s x.val rhs d.development.world.frame) :=
  Proofs.numeric d job family

/-- A written class constraint forces the dictionary-passing realization.
Apply `Numeric.Adapter.Constrained.Body.eval` at any admitted sizes and dictionary arguments. -/
theorem Linked.qualifiedNumeric (d : Linked t ss) {s l ts b p x rhs ns ty}
    (job : Elaboration.Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ d.development.files.jobs)
    (family : p.families ≠ []) (shape : Elaboration.bindingRhs b = some (x, rhs))
    (spec : s.familySpecs.lookup x.val = some (ns, ty)) (needs : Classes.Source.predicates ty ≠ []) :
    ∃ w i, Numeric.Adapter.Constrained.Defines (w := w) d.prepared.types i s x.val rhs d.development.world.frame :=
  Proofs.qualifiedNumeric d job family shape spec needs

/-- An installed Lem type representation with no printer obligation
has two well-formed operands with equal pointed denotations in the final model. -/
theorem Linked.typeReplacement (d : Linked t ss) {s l dst path xs rhs pub}
    (job : Elaboration.Job.install s ⟨l, .directive (.typeRep dst path xs rhs)⟩ pub ∈ d.development.files.jobs)
    (source : (rhs.val matches .backend ..) = false) (checked : pub.metadata = []) :
    ∃ k, pub = Directives.Linker.annotateKey k ∧
      Directives.Linker.Carriers.Site t d.development.world.types s (.directive (.typeRep dst path xs rhs)) k :=
  Proofs.typeReplacement d job source checked

open Directives.Linker.Carriers in
/-- Use with `Expansion.eval`, `holds` or the prover equation laws. -/
theorem Linked.substitutions_agree (d : Linked t ss) :
    Expansion.Agrees (Expansion.table d.substitutions) d.development.world.types :=
  Expansion.linked ⟨d.prepared.groups, d.substitutions⟩ d.development

/-- A foreign term site retains a checked library subject. For list sites
apply `Library.Lists.Records.repAt` with the extension to the final world. -/
theorem Linked.printer (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Elaboration.Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.foreignSites) :
    ∃ w : Elaboration.World, Nonempty (Elaboration.Extension w d.development.world) ∧
      d.prepared.Printer w.frame s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub :=
  Proofs.printer d job

open Elaboration Directives.Linker in
/-- Every field transition uses the dedicated step and exactly its premises. -/
theorem Prepared.fieldPolicy (a : Prepared t) {w v : Frame} {s : Scope} {d : Surface.Decl} {pub}
    (form : Field.IsDirective d.val) :
    ¬ a.rules.declaration w s d pub v ∧
    ∀ cs, a.rules.declarationStep w s d pub v cs → Field.Step a.groups t w s d.val pub v cs :=
  Proofs.fieldPolicy a form

open Elaboration Directives.Linker in
/-- Invert a field spelling at its actual lexical scope. Publication
adds no value alias, even when a value has the same spelling. -/
theorem Linked.fieldAscii (d : Linked t ss) {s l ts path name pub}
    (job : Job.install s ⟨l, .directive (.asciiRep ts .field path name)⟩ pub ∈ d.development.files.jobs) :
    ∃ k, s.visible.fieldAt (components path) = some k ∧ Directives.simpleAscii name ∧ pub = annotateKey k :=
  Proofs.fieldAscii d job

open Elaboration Directives.Linker in
/-- At an external field job, recover the exact allocated slot, selector
scheme and operands. A Lem body still lowers under the original scope
in the final linked world. This gives no equation with the projection. -/
theorem Linked.fieldRepresentation (d : Linked t ss) {s l dst path xs rep pub}
    (job : Job.install s ⟨l, .directive (.termRep dst .field path xs rep)⟩ pub ∈ d.development.files.jobs) :
    ∃ q : Field.Subject d.prepared.groups t s path xs rep, pub = annotateKey q.key ∧
      (Field.tokenOnly rep ∨ ∃ (e : Surface.Expr) (b : Body d.development.world.frag q.sig.scheme),
        rep = .replacement e ∧ Lowers d.development.world s.visible q.sig.params [] Fin.elim0
          (Field.template xs e).val q.sig.result b.erase) :=
  Proofs.fieldRepresentation d job

/-- Exhaustive split for defined, internal representations. The second
case identifies precisely the job consumed by `Directives.Linker.Sized.linked`. -/
theorem Linked.replacement_cases (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Elaboration.Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.development.files.jobs)
    (defined : rep ≠ .undefined)
    (internal : Elaboration.Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∉ d.foreignSites) :
    (pub.families = [] ∧ Directives.Linker.Realized t s (.directive (.termRep dst kind path xs rep)) pub d.development.world) ∨
      ∃ e x, kind = .function ∧ rep = .replacement e ∧ pub = {families := [x]} := by
  apply Proofs.replacement_cases d job defined
  simpa [Linked.foreignSites, job, foreignSite] using internal

/-- Every ordinary defined term representation outside the reported foreign sites
has a lowering of the original replacement and an equation at every assignment. -/
theorem Linked.replacement (d : Linked t ss) {s l dst kind path xs rep pub}
    (job : Elaboration.Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.development.files.jobs)
    (defined : rep ≠ .undefined)
    (internal : Elaboration.Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∉ d.foreignSites)
    (ordinary : pub.families = []) :
    Directives.Linker.Realized t s (.directive (.termRep dst kind path xs rep)) pub d.development.world := by
  rcases d.replacement_cases job defined internal with ⟨_, value⟩ | ⟨_, _, _, _, rfl⟩
  · exact value
  · cases ordinary

/-- Size-polymorphic replacements have one equation for each admitted
assignment. They do not allocate an ordinary rank-one symbol. -/
theorem Prepared.familyRepresentation (a : Prepared t) {w s l dst id xs e p v}
    (h : a.rules.declaration w s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩ p v ∨
      ∃ cs, a.rules.declarationStep w s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩ p v cs)
    (internal : p.metadata = []) (sized : p.families ≠ []) :
    Numeric.Adapter.Declaration t a.types w s (.directive (.termRep dst .function id xs (.replacement e))) p v :=
  Proofs.familyRepresentation a h internal sized

/-- An actual single-value publication by a function representation
recovers the local promise, source checks and final symbol equation. -/
theorem Linked.definesPromise (d : Linked t ss) {s l dst id xs e x}
    (job : Elaboration.Job.install s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩
      {values := [x]} ∈ d.development.files.jobs) :
    Directives.Linker.DefinesPromise t dst s x id xs e d.development.world :=
  Proofs.definesPromise d job

open Elaboration Directives.Linker in
/-- An ordinary inline binding other than an unrestricted bare default has a
lowering and a canonical symbol equation in the final world. Explicit target
lists always satisfy the last premise. -/
theorem Linked.inlineBinding (d : Linked t ss) {s l ts b p}
    (job : Job.install s ⟨l, .value (.inline ts b)⟩ p ∈ d.development.files.jobs)
    (ordinary : OrdinaryInline s (.value (.inline ts b)) p)
    (nonbare : (Fallback.bare? (.value (.inline ts b))).isNone) :
    Realized t s (.value (.inline ts b)) p d.development.world :=
  Proofs.inlineBinding d job ordinary nonbare

open Elaboration Directives.Linker in
/-- An ordinary unrestricted reference either has a checked equation or
defers to its selected sibling. The latter implements the full local
promise. Coverage is required only at the actual installation jobs. -/
theorem Linked.inlineDefault (b : Linked t ss) {s l p} {a : Fallback.Bare}
    (job : Job.install s ⟨l, a.node⟩ p ∈ b.development.files.jobs)
    (first : OrdinaryInline s a.node p)
    (second : ∀ m o q, Fallback.Site t b.source.inputs s l a m o →
      Job.install (s.install p a.node) ⟨m, o.node⟩ q ∈ b.development.files.jobs →
      OrdinaryInline (s.install p a.node) o.node q) :
    Realized t s a.node p b.development.world ∨ Fallback.Discharged b.development s l a p :=
  Proofs.inlineDefault b job first second

/-- An active relation group retains its least predicates and all requested
generated meanings in the final runtime, even after unrelated installations. -/
theorem Linked.relations (d : Linked t ss) {path ts rs rules}
    (src : Elaboration.InSources d.source.inputs path (.relations ts rs rules))
    (on : Elaboration.selected t ts) :
    Indreln.Source.Adapter.Realized d.development.world path rs rules :=
  Indreln.Source.Adapter.source_relations d.prepared.ownsRelations d.development src on

def Linked.signature (d : Linked t ss) := Development.adapted d.development

/-- One embedding preserves all old named claims and has bijective model reduct. -/
theorem linkAfter_continues {more} {d : Linked t ss} {next : Linked t (ss ++ more)}
    (ok : linkAfter d more = .ok next) : Development.Continues d.development next.development :=
  (Proofs.after ok).2.1

/-- Recover the selected interpretations on the final carrier table. -/
theorem prepare_profile {fs full rr profile p} (ok : prepare t fs full rr profile = .ok p) :
    p.collections? = profile.collections? ∧ p.description? = profile.description? ∧
    p.reals? = (rr <|> profile.reals?) ∧
    p.predicates? = (full <|> profile.predicates?).map (fun q => q p.types) :=
  Proofs.prepare_profile ok

theorem linkFiles_prepared {fs p b q rr profile} (ok : linkFiles t fs q rr profile = .ok ⟨p, b⟩) :
    prepare t fs q rr profile = .ok p :=
  (Proofs.filesResult ok).1

theorem linkSources_prepared {q rr profile} {d : Linked t ss} (ok : linkSources t ss q rr profile = .ok d) :
    prepare t d.source.inputs q rr profile = .ok d.prepared :=
  (Proofs.sourcesResult ok).1

theorem Prepared.start_prepared {p : Prepared t} {d : Linked t ss} (ok : p.start ss = .ok d) :
    d.prepared = p :=
  (Proofs.startResult ok).1

theorem linkAfter_prepared {more} {d : Linked t ss} {next : Linked t (ss ++ more)}
    (ok : linkAfter d more = .ok next) : next.prepared = d.prepared :=
  (Proofs.after ok).1

/-- Replay a certified parse without reducing the lexer again. This keeps
the predicate interpretation abstract and pins the complete named result. -/
theorem linkSources_of_files {fs full batch rr profile} (parsed : Elaboration.parseSources ss = .ok fs)
    (ok : linkFiles t fs full rr profile = .ok batch) :
    linkSources t ss full rr profile = .ok ⟨batch.1, fs, parsed, batch.2⟩ := by
  unfold linkSources; split
  · rename_i _ h; cases h.symm.trans parsed
  · rename_i _ h; cases Except.ok.inj (h.symm.trans parsed); rw [ok]; cases batch; rfl

/-- Apply `Build.undefinedSource` and `Build.noImplementation` to a
selected empty representation. Neither runtime table binds its canonical
key, in the final world or in any preceding world. -/
theorem linkSources_separated {q rr profile} {d : Linked t ss} (ok : linkSources t ss q rr profile = .ok d) :
    d.development.separated :=
  (Proofs.sourcesResult ok).2

theorem linkFiles_separated {fs p b q rr profile} (ok : linkFiles t fs q rr profile = .ok ⟨p, b⟩) : b.separated :=
  (Proofs.filesResult ok).2

theorem Prepared.start_separated {p : Prepared t} {d : Linked t ss} (ok : p.start ss = .ok d) :
    d.development.separated :=
  (Proofs.startResult ok).2

theorem linkAfter_separated {more} {d : Linked t ss} {next : Linked t (ss ++ more)}
    (ok : linkAfter d more = .ok next) : next.development.separated :=
  (Proofs.after ok).2.2

/-- Both rooms use the same source declaration and admit exactly the
reducts of the pinned linked contract. A false observation refutes validity. -/
theorem Linked.named_targets (d : Linked t ss) {key : Elaboration.Key} {b : Bool}
    (h : (d.development.claims.map fun c => (c.key, c.run)).lookup key = some b) :
    ∃ p, Development.named d.development key = some p ∧
      ((Development.plain.room d.signature).Entails ∅ p ↔ b = true) ∧
      (∀ V, ((Development.hol4 V).I.obj d.signature).Entails ∅
        (HOL4.FromLem.Family.sentence V p) ↔ b = true) ∧
      ((Development.isabelle.I.obj d.signature).Entails ∅ (ToIsabelle.translate p) ↔ b = true) := by
  obtain ⟨p, found, valid⟩ := Development.named_result d.development h
  exact ⟨p, found, valid, fun V => Set.image_empty _ ▸ (Development.hol4_entails d.signature ∅ p V).symm.trans valid,
    Set.image_empty _ ▸ (Development.isabelle_entails d.signature ∅ p).symm.trans valid⟩

end Silmaril.Logic.Lem.Standard
