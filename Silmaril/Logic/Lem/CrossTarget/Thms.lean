module

public import Silmaril.Logic.Lem.CrossTarget.Patterns.Thms
public import Silmaril.Logic.Lem.CrossTarget.Agreement.Check
public import Silmaril.Logic.Lem.CrossTarget.Alternatives.Thms
public import Silmaril.Logic.Lem.CrossTarget.Replay.Thms
public import Silmaril.Logic.Lem.CrossTarget.Unused.Thms
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Resolution.Thms
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Acceptance
import Silmaril.Proofs.Logic.Lem.CrossTarget.Availability
import Silmaril.Proofs.Logic.Lem.CrossTarget.Source
import Silmaril.Proofs.Logic.Lem.CrossTarget.Qualification
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scope
import Silmaril.Proofs.Logic.Lem.CrossTarget.Compare
import Silmaril.Proofs.Logic.Lem.CrossTarget.Entailment
import Silmaril.Proofs.Logic.Lem.CrossTarget.Preparation

/-! # Source, signature and semantic guarantees of joint Lem checking -/

public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

variable {ss : Sources} {manual : Bool}

/-- No pruning or rewriting of either set of inputs. -/
theorem runs {full? profile} {d : Linked ss manual} (ok : linkSources ss manual full? profile = .ok d) :
    Standard.linkSources .hol ss full? (profile := profile .hol) = .ok d.hol ∧
      Standard.linkSources .isabelle ss full? (profile := profile .isabelle) = .ok d.isa :=
  Proofs.runs ok

/-- Independent policies use the same checks. A successful coverage
procedure and the remaining requirements suffice. -/
theorem Spine.checkSelections_ok {α : Type} {h : Spine .hol ss} {i : Spine .isabelle ss}
    (c : Spine.SelectionChecks h i manual) (coverage : Unit → Check α) {a}
    (ran : coverage () = .ok a) : h.checkSelections i manual coverage = .ok ⟨a, c⟩ :=
  Proofs.selections_ok c coverage ran

/-- Exact for this joint policy, including when the jobs came from resumed developments. -/
theorem compare_iff (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) (manual : Bool) :
    (compare h i manual).isOk ↔ Consistent h i manual :=
  Proofs.check_iff Proofs.compare_ok

/-- Inspect every condition except coverage of excluded ordinary bodies. -/
theorem inspectCoverage_iff (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) (manual : Bool) :
    (inspectCoverage h i manual).isOk ↔ SelectionChecks h i manual :=
  Proofs.inspectCoverage_iff h i manual

/-- No active declarations may be listed as missing coverage. -/
theorem coverage_gap (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) {path l node}
    (mem : (path, ⟨l, node⟩) ∈ coverageGaps h i) :
    InSources h.source.inputs path node ∧ active .hol node = false ∧ active .isabelle node = false :=
  ⟨Proofs.sources.mpr ⟨l, (List.mem_filter.mp mem).1⟩, Proofs.coverage_gap h i mem⟩

/-- An inspection with gaps cannot discharge the joint policy. -/
theorem inspection_strict (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) (manual : Bool) :
    (compare h i manual).isOk ↔ (inspectCoverage h i manual).isOk ∧ coverageGaps h i = [] :=
  Proofs.inspection_strict h i manual

/-- Once both Standard links of the original batch have succeeded,
inspection and an empty residual list decide full joint acceptance. -/
theorem linkSources_inspected {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss}
    {full? profile} (manual : Bool)
    (lh : Standard.linkSources .hol ss full? (profile := profile .hol) = .ok h)
    (li : Standard.linkSources .isabelle ss full? (profile := profile .isabelle) = .ok i) :
    (linkSources ss manual full? profile).isOk ↔ (inspectCoverage h i manual).isOk ∧ coverageGaps h i = [] := by
  rw [← inspection_strict, linkSources, lh, li]
  simp only [Except.mapError, bind, Except.bind]
  cases compare h i manual <;> rfl

/-- Manual mode adds exactly the preceding-val condition. -/
theorem compare_manual (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :
    (compare h i true).isOk ↔ (compare h i false).isOk ∧ Preceded [] (rows h i) := by
  rw [compare_iff, compare_iff]
  exact Proofs.manual_iff

/-- Any consistent pair obtained by these two runs is the combined result. -/
theorem linkSources_iff (d : Linked ss manual)
    (full? : Option ((D : Core.TypeModel) → Standard.Predicates D) := none)
    (profile : (t : Surface.Target) → Standard.Profile t := fun _ => {}) :
    linkSources ss manual full? profile = .ok d ↔
      Standard.linkSources .hol ss full? (profile := profile .hol) = .ok d.hol ∧
      Standard.linkSources .isabelle ss full? (profile := profile .isabelle) = .ok d.isa :=
  ⟨runs, fun ⟨h, i⟩ => Proofs.link_ok h i⟩

theorem Linked.inputs_eq (d : Linked ss manual) : d.hol.source.inputs = d.isa.source.inputs :=
  Except.ok.inj (d.hol.source.parsed.symm.trans d.isa.source.parsed)

/-- The datatype allocation pass has identical results, including errors,
on any two targets. Only lexical hints for empty representations vary. -/
theorem datatypePlan_eq (t u : Surface.Target) (I : Core.TypeModel) (fs : List Surface.File)
    (heads builtins : List Core.TypeCtor) (external : Datatype.Source.Env) :
    Datatype.Adapter.prepareOver t I fs heads builtins external =
      Datatype.Adapter.prepareOver u I fs heads builtins external :=
  Proofs.prepareOver_eq u t fs builtins external

/-- Independent preparations may use different predicate, real and other
operation interpretations. Only layouts and word widths constrain allocation. -/
theorem prepared_same {fs t u} {p : Standard.Prepared t} {q : Standard.Prepared u}
    {a : Standard.Profile t} {b : Standard.Profile u} {f g r s}
    (left : Standard.prepare t fs f r a = .ok p)
    (right : Standard.prepare u fs g s b = .ok q)
    (layouts : p.layouts = q.layouts) (words : a.words? = b.words? := by rfl) :
    p.types = q.types ∧ HEq p.results? q.results? :=
  Proofs.prepared_same left right layouts words

/-- For two whole-source links the parser already supplies the common batch.
Neither joint acceptance nor agreement of the installed functions is required. -/
theorem linked_prepared_same {t u} {p : Standard.Linked t ss} {q : Standard.Linked u ss}
    {a : Standard.Profile t} {b : Standard.Profile u} {f g r s}
    (left : Standard.linkSources t ss f r a = .ok p)
    (right : Standard.linkSources u ss g s b = .ok q)
    (layouts : p.prepared.layouts = q.prepared.layouts) (words : a.words? = b.words? := by rfl) :
    p.prepared.types = q.prepared.types ∧ HEq p.prepared.results? q.prepared.results? := by
  have h := Standard.linkSources_prepared left
  rw [Except.ok.inj (p.source.parsed.symm.trans q.source.parsed)] at h
  exact prepared_same h (Standard.linkSources_prepared right) layouts words

theorem linked_types_eq {t u} {p : Standard.Linked t ss} {q : Standard.Linked u ss}
    {a : Standard.Profile t} {b : Standard.Profile u} {f g r s}
    (left : Standard.linkSources t ss f r a = .ok p)
    (right : Standard.linkSources u ss g s b = .ok q)
    (layouts : p.prepared.layouts = q.prepared.layouts) (words : a.words? = b.words? := by rfl) :
    (world p).types = (world q).types :=
  p.development.files.extension.types_eq.trans
    ((linked_prepared_same left right layouts words).1.trans q.development.files.extension.types_eq.symm)

/-- Whole batches allocate the same carriers when witness constructors
and optional word length configurations agree. -/
theorem Linked.preparation (d : Linked ss manual) {full? profile}
    (ok : linkSources ss manual full? profile = .ok d)
    (witnesses : d.hol.prepared.layouts = d.isa.prepared.layouts)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    d.hol.prepared.types = d.isa.prepared.types ∧ HEq d.hol.prepared.results? d.isa.prepared.results? :=
  linked_prepared_same (runs ok).1 (runs ok).2 witnesses words

theorem Linked.types_eq (d : Linked ss manual) {full? profile}
    (ok : linkSources ss manual full? profile = .ok d)
    (witnesses : d.hol.prepared.layouts = d.isa.prepared.layouts)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    (world d.hol).types = (world d.isa).types :=
  linked_types_eq (runs ok).1 (runs ok).2 witnesses words

/-- No decision procedure for equality of interpretations or witness trees
is needed in batches without generated relation witnesses. -/
@[expose] def Linked.typesEq? (d : Linked ss manual) {full? profile}
    (ok : linkSources ss manual full? profile = .ok d)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    Option (PLift ((world d.hol).types = (world d.isa).types)) :=
  if h : d.hol.prepared.layouts.isEmpty && d.isa.prepared.layouts.isEmpty then
    some ⟨d.types_eq ok (by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact h.1.trans h.2.symm) words⟩
  else none

theorem declarations_iff {fs k node} :
    InSources fs k node ↔ ∃ span, (k, ⟨span, node⟩) ∈ declarations fs := Proofs.sources

theorem Linked.inactive_iff (d : Linked ss manual) {k node} :
    (∃ span, (k, ⟨span, node⟩) ∈ d.inactive) ↔
      InSources d.hol.source.inputs k node ∧ active .hol node = false ∧ active .isabelle node = false := by
  simp only [Linked.inactive, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', declarations_iff]
  exact exists_and_right

/-- Both the primary and the secondary spelling from a source val have
one owner, even when a later include hides them from public view. -/
theorem Linked.specAlias (d : Linked ss manual) {k x y ty}
    (h : InSources d.hol.source.inputs k (.spec x (some y) ty)) :
    d.owner (k ++ [y]) = k ++ [x.val] ∧ d.owner (k ++ [x.val]) = k ++ [x.val] := by
  obtain ⟨_, mem⟩ := declarations_iff.mp h
  exact d.consistent.names _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))

theorem Linked.jobAlias (d : Linked ss manual) {j name k}
    (hj : j ∈ jobs d.hol ++ jobs d.isa) (mem : (name, k) ∈ jobAliases j) :
    d.owner name = k ∧ d.owner k = k :=
  d.consistent.names _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, hj, mem⟩))

theorem Linked.publication (d : Linked ss manual) {s l ts b p x rhs}
    (job : Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ jobs d.hol ++ jobs d.isa)
    (named : Pattern.Linker.lhs? s.visible (.value (.plain ts b)) = none)
    (name : bindingRhs b = some (x, rhs)) :
    d.owner (s.key x.val) ∈ (p.values ++ p.families).map s.key ∧
      (d.owner (s.key x.val) = s.key x.val ∨ s.visible.values.lookup x.val = some (d.owner (s.key x.val))) := by
  simpa only [owns, named, name, Linked.owner, Bool.and_eq_true, decide_eq_true_eq] using d.consistent.owners _ job

/-- All seven targets, including backends outside this run. -/
theorem Audit.exclusive {specs rows} (a : Audit manual specs rows) (t : Surface.Target) :
    ((rows.filter fun s => decide (s.kind = .ordinary) && s.on t).map Site.key).Nodup :=
  Proofs.exclusive a t

/-- An unqualified representation reserves its lexical slot regardless
of whether the joint run selected that backend. -/
theorem Linked.representation (d : Linked ss manual) {k t n args rhs}
    (src : InSources d.hol.source.inputs k (.directive (.termRep t .function ⟨n, []⟩ args rhs))) :
    ∃ l, Site.mk (d.owner (k ++ [n.val])) l .representation (.only [t]) ∈ rows d.hol d.isa := by
  obtain ⟨l, h⟩ := declarations_iff.mp src
  refine ⟨l, List.mem_map.mpr ⟨Site.mk (k ++ [n.val]) l .representation (.only [t]), ?_, rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨_, h, .head _⟩

/-- No later let or representation at a locked lexical slot on any
backend. Unrestricted inline fallbacks can precede a locked write. -/
theorem Audit.locked {specs rows} (a : Audit manual specs rows) (t : Surface.Target) :
    (rows.filter fun s => s.on t && (s.writes || decide (s.kind = .ordinary))).Pairwise
      (fun x y => x.writes → x.tagged → x.key ≠ y.key) :=
  Proofs.locked a t

/-- Use `Build.defined` at a selected target. If neither selected this
ordinary alternative, both links independently rechecked its RHS at
one scheme. A type-only recheck also justifies runtime absence. -/
theorem Linked.covered (d : Linked ss manual) {k ts b}
    (src : Spine.Named (.standard d.hol) (.standard d.isa) k (.value (.plain ts b))) :
    ∃ x rhs, bindingRhs b = some (x, rhs) ∧
      (selected .hol ts ∨ selected .isabelle ts ∨
        ∃ l, (k, ⟨l, .value (.plain ts b)⟩) ∈ declarations d.hol.source.inputs ∧
          (Nonempty (OtherPair d.hol d.isa (k ++ [x.val]) l rhs) ∨
            Nonempty (Unused.Pair (.standard d.hol) (.standard d.isa) k l ts b))) :=
  Proofs.covered d src

/-- Extract the two typed terms for a particular excluded occurrence with
the successful checker. Its evidence distinguishes a live specification
from a source-only name. -/
theorem Linked.rechecked (d : Linked ss manual) {k l ts b x rhs}
    (mem : (k, ⟨l, .value (.plain ts b)⟩) ∈ declarations d.hol.source.inputs)
    (body : bindingRhs b = some (x, rhs)) (h : selected .hol ts = false) (i : selected .isabelle ts = false) :
    (otherPair? d.hol d.isa (k ++ [x.val]) l rhs).isSome ∨
      (Unused.checkPair (.standard d.hol) (.standard d.isa) k l ts b).isOk := by
  simpa only [CrossTarget.covered, body, h, i, Bool.false_or, Option.any, Bool.or_eq_true] using d.consistent.coverage _ mem

/-- The selected alternatives can have different right-hand sides. -/
theorem Linked.aligned (d : Linked ss manual) {k ts us b c x y e f}
    (left : Spine.Named (.standard d.hol) (.standard d.isa) k (.value (.plain ts b)))
    (right : Spine.Named (.standard d.hol) (.standard d.isa) k (.value (.plain us c)))
    (hb : bindingRhs b = some (x, e)) (hc : bindingRhs c = some (y, f))
    (same : d.owner (k ++ [x.val]) = d.owner (k ++ [y.val]))
    (onH : selected .hol ts) (onI : selected .isabelle us) :
    ∃ p, profile (world d.hol) (d.owner (k ++ [x.val])) = some p ∧
      profile (world d.isa) (d.owner (k ++ [y.val])) = some p :=
  Proofs.aligned d left right hb hc same onH onI

/-- If a shared tagged body has ambiguous tuple arity, the two actual
signed jobs independently justify the very same source grouping. -/
theorem Linked.grouped (d : Linked ss manual) {s : Site} (mem : s ∈ rows d.hol d.isa)
    (tags : s.on .hol ≠ s.on .isabelle) (body : s.body)
    (hol : (profile (world d.hol) s.key).isSome) (isa : (profile (world d.isa) s.key).isSome)
    (amb : ((((qualifications d.hol).lookup s.key).map Qualification.plain) <|>
      profile (world d.hol) s.key).any Profile.ambiguous) :
    s.kind = .ordinary ∧ ∃ q, GroupedBody d.hol s.key q ∧ GroupedBody d.isa s.key q := by
  obtain ⟨kind, _, ok⟩ := (d.consistent.typed s mem).tuples tags body hol isa amb
  let pair := (groupedPair? d.hol d.isa s.key).get ok
  exact ⟨kind, pair.val, pair.property⟩

/-- Each ordinary definition job denotes its *own* preceding lowering.
The two symbols belong to one scheme at one canonical identity. -/
theorem Linked.definitions (d : Linked ss manual) {k a b sh si x y}
    (h : Job.definition k a sh x ∈ jobs d.hol) (i : Job.definition k b si y ∈ jobs d.isa) :
    d.owner k = k ∧ Defines (world d.hol) k a sh x ∧ Defines (world d.isa) k b si y ∧
    ∃ s, Nonempty (Binding (world d.hol) (world d.isa) (· = k) s) :=
  Proofs.definitions d h i

/-- In particular, a backend directive cannot leak an installation to
an inactive selection. Some directives have unrestricted lexical effects. -/
theorem installed_iff {t} (d : Standard.Linked t ss) {k node} (needs : requiresAdapter node) :
    (∃ s l p, s.path = k ∧ Job.install s ⟨l, node⟩ p ∈ jobs d ∧
      Installed (world d) s ⟨l, node⟩ p) ↔ InSources d.source.inputs k node ∧ active t node :=
  Proofs.installed d needs

theorem resolves_iff {a b} (h : sameScope a b) (xs k : Key) :
    a.Resolves xs k ↔ b.Resolves xs k := Proofs.resolves h xs k

theorem symbols_eq {a b} (h : sameScope a b) (xs : Key) :
    a.typeAt xs = b.typeAt xs ∧ a.typeBindingAt xs = b.typeBindingAt xs ∧
      a.constructorAt xs = b.constructorAt xs := Proofs.symbols h xs

theorem Linked.publicKey (d : Linked ss manual) {xs k j} (h : (exports d.hol).Resolves xs k)
    (i : (exports d.isa).Resolves xs j) : k = j :=
  ((resolves_iff d.consistent.publicScope xs k).mp h).unique i

/-- Include developments built with independent combined policies.
At any shared occurrence both original jobs see the same name resolution. -/
theorem Spine.SelectionChecks.claimed {hol : Spine .hol ss} {isa : Spine .isabelle ss}
    (ok : Spine.SelectionChecks hol isa manual) {k kind ts n e}
    (src : InSources hol.source.inputs k (.claim kind ts n e))
    (h : selected .hol (claimTargets kind ts)) (i : selected .isabelle (claimTargets kind ts)) :
    ∃ a ∈ hol.development.obligations, ∃ b ∈ isa.development.obligations,
      a.key = k ++ [n.val] ∧ b.key = k ++ [n.val] ∧ a.source = e ∧ b.source = e ∧
      a.kind = kind ∧ b.kind = kind ∧ sameScope a.scope b.scope :=
  Proofs.claimed ok src h i

theorem Linked.claimed (d : Linked ss manual) {k kind ts n e}
    (src : InSources d.hol.source.inputs k (.claim kind ts n e))
    (h : selected .hol (claimTargets kind ts)) (i : selected .isabelle (claimTargets kind ts)) :
    ∃ a ∈ d.hol.development.obligations, ∃ b ∈ d.isa.development.obligations,
      a.key = k ++ [n.val] ∧ b.key = k ++ [n.val] ∧ a.source = e ∧ b.source = e ∧
      a.kind = kind ∧ b.kind = kind ∧ sameScope a.scope b.scope :=
  Spine.SelectionChecks.claimed d.consistent.toSelectionChecks src h i

/-- The ordinary class log contributes exactly the nonempty prefixes. -/
theorem classQualification_iff {t} (d : Standard.Linked t ss) {k q} :
    (k, .value q) ∈ qualifications d ↔ q.needs ≠ [] ∧
      (.definition k q ∈ classNotes d ∨ ∃ ps, .specification k (ps, q) ∈ classNotes d) :=
  Proofs.class_iff d

theorem numericQualification_iff {t} (d : Standard.Linked t ss) {k q} :
    (k, .family q) ∈ qualifications d ↔ (k, q) ∈ numericNotes d :=
  Proofs.numeric_iff d

theorem checkQualifications_iff (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (sites : List Site) : (checkQualifications h i sites).isOk ↔ QualifiedMatch h i :=
  Proofs.check_iff (Proofs.qualifications_ok sites)

/-- Includes type-only declarations and keys hidden from public lookup. -/
theorem Linked.retained (d : Linked ss manual) {k q}
    (h : (declared d.hol.development k).isSome) (i : (declared d.isa.development k).isSome) :
    ((k, q) ∈ qualifications d.hol ↔ (k, q) ∈ qualifications d.isa) ∧
    ((k, q) ∈ qualifications d.hol → declared d.hol.development k = some q.lower ∧
      declared d.isa.development k = some q.lower) :=
  Proofs.retained d h i

/-- Every successful joint lookup, including through an alias, finds the
same optional prefix with its class identities and parameter indices. -/
theorem Linked.sharedQualifications (d : Linked ss manual) {name}
    (x : Shared (world d.hol) (world d.isa) (exports d.hol) (exports d.isa) name) :
    (qualifications d.hol).lookup x.key = (qualifications d.isa).lookup x.key :=
  Proofs.shared_qualifications d x

/-- Exact even for independently supplied namespaces. -/
theorem require_iff (u v : World) (a b : Namespace) (name : Key) (sp : Surface.Span) :
    (CrossTarget.require u v a b name sp).isOk ↔
    ∃ k p, a.Resolves name k ∧ b.Resolves name k ∧ profile u k = some p ∧ profile v k = some p :=
  Proofs.require_iff u v a b name sp

section
variable {t u : Surface.Target} {r r' : Registry} {w v : World} {xs ys : List Surface.File}
variable {a : Build t r w xs} {b : Build u r' v ys}

/-- A known ordinary scheme belongs either to a live typed constant or to
an unavailable declaration without a constant or numeric family. -/
theorem declared_iff {k s} : declared a k = some (.value s) ↔
    (∃ c, a.world.lookup k = some ⟨s, c⟩) ∨
      ((publicNames a.exports).unavailable k = some s ∧ a.world.lookup k = none ∧ a.world.familyAt k = none) :=
  Proofs.declared

theorem checkAvailability_iff : (checkAvailability a b).isOk ↔ Availability a b :=
  Proofs.check_iff Proofs.availability_ok

theorem Availability.swap (av : Availability a b) : Availability b a :=
  ⟨av.right, av.left, fun p h => (av.schemes p (List.mem_append.mpr (List.mem_append.mp h).symm)).symm⟩

/-- A type-only qualified job retains its original constraints. Both
selections know the plain scheme. Use `swap` for the opposite direction. -/
theorem Availability.qualified (ok : Availability a b) {s d p x sig}
    (job : Job.install s d p ∈ a.files.jobs) (issued : p.qualifiedUnavailable = some (x, sig)) :
    ∃ n ty, n.val = x ∧ InSources xs s.path (.spec n none ty) ∧ Classes.Source.predicates ty ≠ [] ∧
      SpecifiesIn s.visible (Classes.Source.withoutClasses ty) sig ∧
      (s.key x, sig) ∈ a.exports.unavailable ∧
      declared a (s.key x) = some (.value sig.scheme) ∧ declared b (s.key x) = some (.value sig.scheme) := by
  obtain ⟨n, ty, val, name, preds, valid, _, mem⟩ := a.qualifiedUnavailable job issued
  exact ⟨n, ty, name, val ▸ (a.install_origin job).1, preds, valid, mem, ok.schemes _ (List.mem_append_left _ mem)⟩

/-- Apply to `d.consistent.availability` or its swap. A selected empty
representation came from a checked val in the original scope. No earlier
world provides an implementation. The other selection knows the same scheme. -/
theorem Availability.undefined (ok : Availability a b) {k dst path args}
    (src : InSources xs k (.directive (.termRep dst .function path args .undefined)))
    (on : active t (.directive (.termRep dst .function path args .undefined))) :
    ∃ (sc : Scope) (n : Surface.Name) (ascii : Option String) (ty : Surface.Scheme) (sig : Signature) (ns : Namespace),
      let id := k ++ [n.val]
      sc.path = k ∧ sc.visible.Resolves (components path) id ∧
      InSources xs k (.spec n ascii ty) ∧ SpecifiesIn ns ty sig ∧
      (id, sig) ∈ a.exports.unavailable ∧
      (∀ before, Extension before a.world → before.lookup id = none ∧ before.familyAt id = none) ∧
      declared b id = some (.value sig.scheme) :=
  Proofs.undefined ok src on

end

/-- Every public spelling of a key unavailable on either selection fails
the joint runtime lookup, including re-exports and forward aliases. -/
theorem Linked.refuse (d : Linked ss manual) {name k sig}
    (mem : (k, sig) ∈ d.hol.development.exports.unavailable ++ d.isa.development.exports.unavailable)
    (res : (exports d.hol).Resolves name k) (sp : Surface.Span) :
    (d.require name sp).isOk = false :=
  Proofs.refuse d mem res sp

theorem value_iff {w k s} : profile w k = some (.value s) ↔ ∃ c, w.lookup k = some ⟨s, c⟩ :=
  ⟨Proofs.value, by rintro ⟨c, h⟩; simp [profile, h]⟩

theorem family_iff {w k s} : profile w k = some (.family s) ↔
    w.lookup k = none ∧ ∃ f, w.familyAt k = some f ∧ f.profile = s :=
  ⟨Proofs.family, by rintro ⟨h, f, e, rfl⟩; simp [profile, h, e]⟩

theorem Shared.binding {u v a b xs s keys} (r : Shared u v a b xs)
    (sig : r.sig = .value s) (ok : keys r.key) :
    ∃ c : Binding u v keys s, c.key = r.key := by
  obtain ⟨x, hx⟩ := value_iff.mp (sig ▸ r.left)
  obtain ⟨y, hy⟩ := value_iff.mp (sig ▸ r.right)
  exact ⟨⟨r.key, ok, x, y, hx, hy⟩, rfl⟩

/-- The joint public lookup works with the existing typed shallow client. -/
theorem Linked.shallow (d : Linked ss manual) {xs s}
    (r : Shared (world d.hol) (world d.isa) (exports d.hol) (exports d.isa) xs) (sig : r.sig = .value s) :
    ∃ h i, Shallow.value? d.hol.development xs s = some h ∧ Shallow.value? d.isa.development xs s = some i ∧
      h.key = r.key ∧ i.key = r.key := by
  obtain ⟨x, hx⟩ := value_iff.mp (sig ▸ r.left)
  obtain ⟨y, hy⟩ := value_iff.mp (sig ▸ r.right)
  exact ⟨⟨_, r.hol, x, hx⟩, ⟨_, r.isa, y, hy⟩, Shallow.Value.find _, Shallow.Value.find _, rfl, rfl⟩

theorem Shared.family {u v a b xs s} (r : Shared u v a b xs) (sig : r.sig = .family s) :
    ∃ f g, u.familyAt r.key = some f ∧ v.familyAt r.key = some g ∧ f.profile = s ∧ g.profile = s := by
  obtain ⟨_, f, hf, h⟩ := family_iff.mp (sig ▸ r.left)
  obtain ⟨_, g, hg, i⟩ := family_iff.mp (sig ▸ r.right)
  exact ⟨f, g, hf, hg, h, i⟩

/-- Higher-order clients may use any common fragment, including
`dependencies u v keys` with its two scheme-preserving maps. -/
theorem eval_agree {D : Core.TypeModel} {F G H n m a} {Γ : Core.Ctx n m}
    (M : @Core.Model D G) (N : @Core.Model D H) (f : Core.Hom F G) (g : Core.Hom F H)
    (agree : ∀ s c δ, M s (f s c) δ = N s (g s c) δ)
    (t : Core.Term F Γ a) (δ : Core.TyEnv n) (ρ : @Core.Env _ _ D δ Γ) :
    letI := D
    (t.map f).eval M δ ρ = (t.map g).eval N δ ρ := by
  let _ := D
  rw [Core.Term.eval_map g]
  exact Core.Term.eval_map_of_agree f (N.reduct g) M agree δ t ρ

/-- Recover equal denotations from saved definitions with a common body
and agreement on its dependencies. No equality of the defined symbols
is assumed. -/
theorem saved_agree {D : Core.TypeModel} {F G H : Core.Fragment} {M : @Core.Model D G}
    {N : @Core.Model D H} {l r k s} (a : SavedBody M l k) (b : SavedBody N r k)
    (f : Core.Hom F G) (g : Core.Hom F H) (t : Body F s)
    (hl : a.expansion = ⟨s, t.map f⟩) (hr : b.expansion = ⟨s, t.map g⟩)
    (agree : ∀ i c δ, M i (f i c) δ = N i (g i c) δ) :
    ∃ x y, l k = some ⟨s, x⟩ ∧ r k = some ⟨s, y⟩ ∧ ∀ δ, M s x δ = N s y δ :=
  Proofs.saved a b f g t hl hr agree

theorem run_agree {D : Core.TypeModel} {u v : World} {F : Core.Fragment}
    (hu : u.types = D) (hv : v.types = D) (a : Claim u) (b : Claim v)
    (f : Core.Hom F u.frag) (g : Core.Hom F v.frag) (t : ClosedBool F)
    (hl : a.term = t.map f) (hr : b.term = t.map g)
    (agree : ∀ s c δ, u.runtimeAt hu s (f s c) δ = v.runtimeAt hv s (g s c) δ) :
    a.run = b.run := by
  rw [a.run_at hu, b.run_at hv, hl, hr]
  exact @eval_agree D _ _ _ _ _ _ _ _ _ f g agree t _ _

section
open Core
open Directives.Linker (compareBodiesWith)

/-- Verify both images with the existing beta and typed-symbol checker.
Only primitives of the shared fragment require semantic agreement. -/
theorem checked_agree {u v : World} {D : TypeModel} {F : Fragment}
    (hu : u.types = D) (hv : v.types = D)
    (f : Hom F u.frag) (g : Hom F v.frag)
    (agree : ∀ s c δ, u.runtimeAt hu s (f s c) δ = v.runtimeAt hv s (g s c) δ)
    {s : Scheme} (x : Body u.frag s) (y : Body v.frag s) (t : Body F s)
    (left : (compareBodiesWith u.symbolEq x (t.map f)).isSome)
    (right : (compareBodiesWith v.symbolEq y (t.map g)).isSome) :
    letI := D
    x.value (u.runtimeAt hu) = y.value (v.runtimeAt hv) := by
  let _ := D
  rw [((compareBodiesWith u.symbolEq x (t.map f)).get left).down D,
      ((compareBodiesWith v.symbolEq y (t.map g)).get right).down D]
  exact funext fun δ => eval_agree (u.runtimeAt hu) (v.runtimeAt hv) f g agree t δ _

/-- A pair of inclusions supplies the agreement premise for actual
linked claims. Only their syntax relative to the common term is tested. -/
theorem run_checked {u v : World} {D : TypeModel} {F : Fragment}
    (hu : u.types = D) (hv : v.types = D) (a : Claim u) (b : Claim v)
    (M : @Model D F) (f : @Pattern.Includes D _ _ (u.runtimeAt hu) M)
    (g : @Pattern.Includes D _ _ (v.runtimeAt hv) M) (t : ClosedBool F)
    (left : (compareBodiesWith u.symbolEq (s := ⟨0, .bool⟩) a.term (t.map f.hom)).isSome)
    (right : (compareBodiesWith v.symbolEq (s := ⟨0, .bool⟩) b.term (t.map g.hom)).isSome) :
    a.run = b.run := by
  rw [a.run_at hu, b.run_at hv]
  have eq := f.agrees.trans g.agrees.symm
  exact congrFun (checked_agree hu hv f.hom g.hom (fun s c => congrFun (congrFun (congrFun eq s) c))
    (s := ⟨0, .bool⟩) a.term b.term t left right) Fin.elim0

end

/-- Each prover receives its own selection and its own linked contract. -/
theorem Linked.named (d : Linked ss manual) {k x y}
    (h : (observations d.hol).lookup k = some x) (i : (observations d.isa).lookup k = some y) :
    ∃ p q, Development.named d.hol.development k = some p ∧ Development.named d.isa.development k = some q ∧
      (∀ V, ((Development.hol4 V).I.obj d.hol.signature).Entails ∅
        (HOL4.FromLem.Family.sentence V p) ↔ x = true) ∧
      ((Development.isabelle.I.obj d.isa.signature).Entails ∅ (ToIsabelle.translate q) ↔ y = true) := by
  obtain ⟨p, ph, _, hol, _⟩ := d.hol.named_targets h
  obtain ⟨q, qi, _, _, isa⟩ := d.isa.named_targets i
  exact ⟨p, q, ph, qi, hol, isa⟩

open Core in
/-- For the image of a common fragment, entailment under arbitrary
translated premises agrees when carriers and primitive meanings agree.
The rest of the two developments can differ. -/
theorem Linked.entails_agree {D : TypeModel} {F : Fragment} (d : Linked ss manual)
    (hu : (world d.hol).types = D) (hv : (world d.isa).types = D)
    (f : Hom F (world d.hol).frag) (g : Hom F (world d.isa).frag)
    (agree : ∀ s c δ, (world d.hol).runtimeAt hu s (f s c) δ = (world d.isa).runtimeAt hv s (g s c) δ)
    (ps : Set (Sentence F)) (q : Sentence F) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map f '' ps)) (HOL4.FromLem.Family.sentence V (q.map f)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map g '' ps)) (ToIsabelle.translate (q.map g)) :=
  Proofs.entails d hu hv f g agree ps q V

open Core Scheduling.Isolation in
/-- A checked chain supplies maps that preserve the named symbols.
The same maps work for all premise sets in the agreeing fragment. -/
theorem Linked.entails_on (d : Linked ss manual) {u : World} (agree : AgreesOn u (world d.hol) (world d.isa)) :
    ∃ (f : ScopeMap u (world d.hol)) (g : ScopeMap u (world d.isa)),
      ∀ (ps : Set (Sentence u.frag)) (q : Sentence u.frag) (V : HOL4.FromLem.Family.Supply),
        ((Development.hol4 V).I.obj d.hol.signature).Entails
          (HOL4.FromLem.Family.sentence V '' (Sentence.map f.hom '' ps))
          (HOL4.FromLem.Family.sentence V (q.map f.hom)) ↔
        (Development.isabelle.I.obj d.isa.signature).Entails
          (ToIsabelle.translate '' (Sentence.map g.hom '' ps)) (ToIsabelle.translate (q.map g.hom)) := by
  obtain ⟨f, g, h⟩ := agree
  exact ⟨f, g, Proofs.entails_reduct d f.hom g.hom h⟩

end Silmaril.Logic.Lem.CrossTarget
