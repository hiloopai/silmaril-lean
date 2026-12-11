module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Sites
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Field

/-! # Lexical effects, external status and the record equation for field directives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {p xs rep}

theorem Subject.canonical (q : Subject P t s p xs rep) :
    q.key = q.selector.active.header.modulePath ++ [q.selector.id.record.label q.selector.id.slot] :=
  Option.some.inj (q.found.symm.trans q.selector.visible)

/-- Neither spelling nor representation adds an ordinary value. -/
theorem value_names (s : Scope) (k : Key) (d : Surface.DeclNode) :
    let out := s.install (annotateKey k) d
    out.visible.values = s.visible.values ∧ out.exports.values = s.exports.values :=
  ⟨rfl, rfl⟩

theorem spellings (s : Scope) (ts : Surface.Targets) (p : Surface.Path) (name : String) (k : Key) (x : String) :
    let out := s.install (annotateKey k) (.directive (.asciiRep ts .field p name))
    out.visible.fieldAt [x] = (if ts == .all && name == x then some k else s.visible.fieldAt [x]) ∧
    out.exports.fieldAt [x] = (if ts == .all && name == x then some k else s.exports.fieldAt [x]) :=
  Proofs.spellings s ts p name k x

/-- An imported subject need not be opened or included to re-export
its selector under a new spelling. This also covers sized records. -/
theorem exported_shapes (s : Scope) (p : Surface.Path) (name : String) (k : Key) (m : Namespace)
    (hm : s.visible.ContainsModule (components p).dropLast m) :
    let out := s.install (annotateKey k) (.directive (.asciiRep .all .field p name))
    (∀ f, m.symbols.fieldKeys.lookup k = some f → out.exports.symbols.fieldKeys.lookup k = some f) ∧
    (∀ f, m.symbols.indexedFields.lookup k = some f → out.exports.symbols.indexedFields.lookup k = some f) :=
  Proofs.shapes s p name k m hm

theorem external_site {ss l dst pub} (d : Standard.Linked t ss)
    (job : Job.install s ⟨l, .directive (.termRep dst .field p xs rep)⟩ pub ∈ d.development.files.jobs) :
    let j := Job.install s ⟨l, .directive (.termRep dst .field p xs rep)⟩ pub
    j ∈ d.foreignSites ∧ Standard.VerifiedTargets.termKey? j = none :=
  ⟨List.mem_filter.mpr ⟨job, rfl⟩, rfl⟩

/-- A semantic test for **any** candidate at a type instance, including
functions returned by a selector. It suffices and is necessary to
return the specified component on every tuple of constructor inputs. -/
theorem Subject.agreement_iff (q : Subject P t s p xs rep) {n}
    (σ : Fin q.selector.head.arity → Ty n) (δ : TyEnv n)
    (g : @Val _ P.types δ (q.selector.scheme.body.subst σ)) :
    letI := P.types
    let b := (q.selector.record σ).branch
    let j := q.selector.id.slot
    g = (fun x => b.project δ x j) ↔ ∀ fields, g (b.build δ fields) = fields j :=
  Proofs.agreement (q.selector.record σ).branch (q.selector.record σ).single q.selector.id.slot δ g

end Silmaril.Logic.Lem.Directives.Linker.Field
