module

public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Unavailable
import Silmaril.Proofs.Logic.Lem.Elaboration.Unavailable.Origin

/-! # Provenance and absence of implementations for unavailable Lem names -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Unavailable

variable {t : Surface.Target} {w v : World} {reg : Registry} {fs : List Surface.File}
variable {k : Key} {sig : Signature} {s : Scope} {d : Surface.Decl} {p : Publication}

/-- Nested blocks start with no local spellings. On return the original
promises still govern the rest of the parent block. -/
theorem Unavailable.sites_module (t : Surface.Target) (path : Key) (names : List (String × String))
    (x : Surface.Name) (span : Surface.Span) (xs ys : List Surface.Decl) :
    sites t path names (⟨span, .moduleDef x xs⟩ :: ys) =
      sites t (path ++ [x.val]) [] xs ++ sites t path names ys := rfl

/-- Every type-only publication or active empty directive satisfies the common source rules,
regardless of which policy supplied the installation. -/
theorem Build.unavailableEffect (b : Build t reg w fs) (h : Job.install s d p ∈ b.files.jobs)
    (needed : Unavailable.required p d.val) : Unavailable.Effect t s d.val p :=
  Proofs.unavailable_effect b h needed

/-- Both spellings in the original val denote one identity, with the declaration
and its signature recorded in the export table. -/
theorem Unavailable.spec_names (s : Scope) (n : Surface.Name) (ascii : Option String) (ty : Surface.Scheme)
    (sig : Signature) (await : Bool) {y : String} (name : y ∈ n.val :: ascii.toList) :
    let out := s.install (specPub n.val ascii sig await) (.spec n ascii ty)
    out.visible.values.lookup y = some (s.key n.val) ∧ out.exports.values.lookup y = some (s.key n.val) ∧
    out.exports.symbols.sources.lookup (s.key n.val) = some (.spec n ascii ty) ∧
    out.exports.unavailableAt (s.key n.val) = some sig :=
  Proofs.spec_names s n ascii ty sig await name

/-- A qualified publication keeps the original constraints under the
same name as the underlying signature. -/
theorem Unavailable.qualified_names (s : Scope) (n : Surface.Name) (ty : Surface.Scheme)
    (sig : Signature) :
    let out := s.install (qualifiedPub n.val sig) (.spec n none ty)
    out.visible.values.lookup n.val = some (s.key n.val) ∧ out.exports.values.lookup n.val = some (s.key n.val) ∧
    out.exports.symbols.sources.lookup (s.key n.val) = some (.spec n none ty) ∧
    out.exports.unavailableAt (s.key n.val) = some sig := by
  simp [Scope.install, qualifiedPub, Scope.publish, Namespace.overlay, Namespace.values,
    Namespace.unavailableAt, Namespace.symbols, Publication.typeNames]

/-- Invert a type-only job to its source val and type formation in the frozen namespace.
Its canonical signature survives in the registry even if a later open shadows the spelling. -/
theorem Build.unavailableSpec (b : Build t reg w fs) {x ascii}
    (job : Job.install s d p ∈ b.files.jobs) (h : p.unavailable = some (x, ascii, sig)) :
    ∃ n ty, d.val = .spec n ascii ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
      p = specPub x ascii sig p.awaitUndefined ∧ (s.key x, sig) ∈ b.exports.unavailable :=
  Proofs.unavailable_spec b job h

/-- The locked registry entry of a constrained val is always backed by
its original declaration. This publication cannot also add a callable key. -/
theorem Build.qualifiedUnavailable (b : Build t reg w fs) {x}
    (job : Job.install s d p ∈ b.files.jobs) (h : p.qualifiedUnavailable = some (x, sig)) :
    ∃ n ty, d.val = .spec n none ty ∧ n.val = x ∧ Classes.Source.predicates ty ≠ [] ∧
      SpecifiesIn s.visible (Classes.Source.withoutClasses ty) sig ∧
      p = qualifiedPub x sig ∧ (s.key x, sig) ∈ b.exports.unavailable :=
  Proofs.qualified_unavailable b job h

/-- A type-only alias has a preceding signature and exports the original canonical key. -/
theorem Build.unavailableAlias (b : Build t reg w fs) {name}
    (job : Job.install s d p ∈ b.files.jobs) (h : (name, k) ∈ p.unavailableAliases) :
    ∃ path sig, d.val = .directive (.asciiRep .all .function path name) ∧
      s.visible.unavailableAt k = some sig ∧
      (s.install p d.val).visible.values.lookup name = some k ∧
      (s.install p d.val).exports.values.lookup name = some k ∧
      (k, sig) ∈ b.exports.unavailable :=
  Proofs.unavailable_alias b job h

/-- Exact registry membership when all imports belong to the checked
development. Nested modules and re-exports may repeat an entry. -/
theorem Build.unavailable_iff (b : Build t [] w fs) :
    (k, sig) ∈ b.exports.unavailable ↔ Issued b.files.jobs k sig :=
  Proofs.unavailable_iff b

/-- Every type-only signature read by an installer originates strictly
before this occurrence in dependency order, even for equal source spans. -/
theorem Build.unavailableBefore (b : Build t [] w fs) {pre post}
    (atJob : b.files.jobs = pre ++ Job.install s d p :: post)
    (found : s.visible.unavailableAt k = some sig) : Issued pre k sig :=
  Proofs.unavailable_before b atJob found

/-- The type-only alias is backed by an earlier plain or qualified val,
including when the alias refers to a re-export from a different file. -/
theorem Build.unavailableAliasBefore (b : Build t [] w fs) {pre post y}
    (atJob : b.files.jobs = pre ++ Job.install s d p :: post) (alias : (y, k) ∈ p.unavailableAliases) :
    ∃ sig, s.visible.unavailableAt k = some sig ∧ Issued pre k sig := by
  have job : Job.install s d p ∈ b.files.jobs := by rw [atJob]; simp
  obtain ⟨_, sig, _, found, _⟩ := b.unavailableAlias job alias
  exact ⟨sig, found, b.unavailableBefore atJob found⟩

/-- An awaited val needs an actual selected empty directive in its own block.
Its spelling resolves to that val and its formals fit the original scheme. -/
theorem Build.confirmedUndefined (b : Build t reg w fs) {x ascii}
    (job : Job.install s d p ∈ b.files.jobs) (h : p.unavailable = some (x, ascii, sig))
    (await : p.awaitUndefined) :
    ∃ sc : Scope, ∃ dst n xs, sc.path = s.path ∧ (dst == t) ∧
      InSources fs s.path (.directive (.termRep dst .function ⟨n, []⟩ xs .undefined)) ∧
      sc.visible.values.lookup n.val = some (s.key x) ∧ sc.pendingUndefined.lookup x = some sig ∧
      Directives.operandsOK .function (formals sig.result) xs .undefined :=
  Proofs.confirmed b job h await

/-- In the reverse direction, every selected empty function representation in the inputs
refers to a preceding val at its checked type. -/
theorem Build.undefinedSource (b : Build t reg w fs) {dst path xs}
    (src : InSources fs k (.directive (.termRep dst .function path xs .undefined)))
    (on : active t (.directive (.termRep dst .function path xs .undefined))) :
    ∃ (sc : Scope) (n : Surface.Name), ∃ ascii ty sig ns,
      sc.path = k ∧ sc.visible.Resolves (components path) (k ++ [n.val]) ∧
      InSources fs k (.spec n ascii ty) ∧ SpecifiesIn ns ty sig ∧
      sc.pendingUndefined.lookup n.val = some sig ∧ (k ++ [n.val], sig) ∈ b.exports.unavailable :=
  Proofs.undefined_source b src on

/-- The full registry, including old and hidden imports, passes the collision check. -/
theorem linkAfter_separated {r D prev hooks} {a : DevelopmentWith r D prev} {b : DevelopmentWith r D (prev ++ fs)}
    (ok : linkAfter hooks a fs = .ok b) : b.separated :=
  Proofs.separated_after ok

/-- Successful source linking checks that the two runtime tables exclude type-only keys. -/
theorem linkSourcesWith_separated {r D hooks ss} {b : SourceDevelopmentWith r D ss}
    (ok : linkSourcesWith r D hooks ss = .ok b) : b.development.separated :=
  Proofs.separated_source ok

/-- Neither a private constant nor a numeric specialization can inhabit
the key anywhere in a checked chain. Use the identity extension for the
final world. Saved bodies require an ordinary lookup by construction. -/
theorem Build.noImplementation (b : Build t reg w fs) (checked : b.separated)
    (recorded : (k, sig) ∈ b.exports.unavailable) (prior : Extension v b.world) :
    v.lookup k = none ∧ v.familyAt k = none :=
  Proofs.vacant_before prior (List.all_eq_true.mp checked _ recorded)

/-- Lookup from the public root or any nested module recovers a checked
source signature and excludes both runtime channels throughout the chain. -/
theorem Build.publicUnavailable (b : Build t [] w fs) (checked : b.separated) {path ns}
    (scope : (publicNames b.exports).ContainsModule path ns)
    (found : ns.unavailableAt k = some sig) (prior : Extension v b.world) :
    Issued b.files.jobs k sig ∧ v.lookup k = none ∧ v.familyAt k = none := by
  have issued := Proofs.public_unavailable b scope found
  exact ⟨issued, b.noImplementation checked (b.unavailable_iff.mpr issued) prior⟩

/-- No installer, including one operating after this publication, can
place a callable homonym at the canonical key in a separated chain. -/
theorem Build.qualifiedAbsent (b : Build t reg w fs) {x}
    (job : Job.install s d p ∈ b.files.jobs) (h : p.qualifiedUnavailable = some (x, sig))
    (checked : b.separated) (prior : Extension v b.world) :
    p.values = [] ∧ p.families = [] ∧ v.lookup (s.key x) = none ∧ v.familyAt (s.key x) = none := by
  obtain ⟨_, _, _, _, _, _, rfl, issued⟩ := b.qualifiedUnavailable job h
  exact ⟨rfl, rfl, b.noImplementation checked issued prior⟩

end Silmaril.Logic.Lem.Elaboration
