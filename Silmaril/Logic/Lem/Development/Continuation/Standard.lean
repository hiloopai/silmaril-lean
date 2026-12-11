module

public import Silmaril.Logic.Lem.Numeric.Adapter.Thms
public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Development.Continuation.Thms
import Silmaril.Logic.Lem.Resolution.Modules.Thms
import Silmaril.Proofs.Logic.Lem.Development.Standard

/-! # Incremental linking under the standard Lem policy -/

public section

namespace Silmaril.Logic.Lem.Development

open Elaboration (Build Sources parseSources)

variable {t : Surface.Target} {ss more : Sources} {a : Standard.Linked t ss}
  {b : Standard.Linked t (ss ++ more)}

/-- Recover the exact checked suffix to reason with any import contract
or installation policy, without rerunning prefix preparation. -/
theorem standard_append (ok : Standard.linkAfter a more = .ok b) :
    ∃ fs, parseSources more = .ok fs ∧
      ∃ (suffix : Build a.prepared.rules.target a.development.exports a.development.world fs)
        (parsed : parseSources (ss ++ more) = .ok (a.source.inputs ++ fs)),
        b = ⟨a.prepared, _, parsed, a.development.append suffix⟩ :=
  Proofs.standard_append ok

theorem standard_prepared (ok : Standard.linkAfter a more = .ok b) : b.prepared = a.prepared := by
  obtain ⟨_, _, _, _, rfl⟩ := standard_append ok
  rfl

/-- Recorded foreign obligations survive continuation in their original
order. This property does not discharge those obligations. -/
theorem standard_foreignSites (ok : Standard.linkAfter a more = .ok b) :
    a.foreignSites <+: b.foreignSites := by
  obtain ⟨_, _, suffix, _, rfl⟩ := standard_append ok
  refine ⟨suffix.files.jobs.filter Standard.foreignSite, ?_⟩
  simp only [Standard.Linked.foreignSites, Standard.Linked.development, Build.append, jobs_append,
    List.filter_append]

/-- The cast uses equality of the actual prepared tables. The two
successful lookups can be through different public modules. -/
theorem standard_value_eq (ok : Standard.linkAfter a more = .ok b) {s : Core.Scheme} {x y : Elaboration.Key}
    (old : Shallow.Value a.development x s) (now : Shallow.Value b.development y s)
    (eq : old.key = now.key) (δ : Core.TyEnv s.arity) :
    old.apply δ = cast (congrArg (fun p : Standard.Prepared t => @Core.Val _ p.types δ s.body)
      (standard_prepared ok)) (now.apply δ) := by
  obtain ⟨_, _, suffix, _, rfl⟩ := standard_append ok
  exact append_value_eq a.development suffix old now eq δ

/-- Every old public spelling survives a successful continuation at its
original scheme and retains its native meaning. -/
theorem standard_value (ok : Standard.linkAfter a more = .ok b) {s : Core.Scheme} {path : Elaboration.Key}
    (old : Shallow.Value a.development path s) :
    ∃ now, Shallow.value? b.development path s = some now ∧ now.key = old.key ∧
      ∀ δ, old.apply δ = cast (congrArg (fun p : Standard.Prepared t => @Core.Val _ p.types δ s.body)
        (standard_prepared ok)) (now.apply δ) := by
  obtain ⟨_, _, suffix, _, rfl⟩ := standard_append ok
  obtain ⟨now, found, key, _, eq⟩ := a.development.append_value suffix old
  exact ⟨now, found, key, fun δ => (eq δ).symm⟩

open Elaboration (World Extension Key Namespace components)

variable {u v : World} {k : Key} {ns ns' : Namespace} {x y : Surface.Path} {σ : Core.Ty 0}
  {sizes : List Nat} {args : List (Core.Ty 0)} {q : Numeric.Family u.frag}

/-- Two explicit imports may use different spellings for the same canonical
family. Compare them at identical numeric and type arguments on retained
carriers, even when the erased result type hides some of those arguments. -/
theorem family_import_eq (e : Extension u v) {I : Core.TypeModel} (hd : u.types = I)
    (old : Numeric.Adapter.Imported u ns x sizes args σ)
    (now : Numeric.Adapter.Imported v ns' y sizes args σ)
    (first : ns.Resolves (components x) k) (second : ns'.Resolves (components y) k)
    (found : u.familyAt k = some q) :
    letI := I
    old.term.value (u.runtimeAt hd) Fin.elim0 = now.term.value (v.runtimeAt (e.types_eq.trans hd)) Fin.elim0 :=
  Proofs.family_import_eq e hd old now first second found

end Silmaril.Logic.Lem.Development
