module

public import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs
public import Silmaril.Logic.Lem.Resolution.Modules.Thms
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Projection
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Private
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Layout
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Agreement
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Files

/-! # Public Lem names before and after lowering and linking -/

public section
namespace Silmaril.Logic.Lem.Elaboration
open Lexical
variable {ns m : Namespace} {path k : Key} {t t' : Surface.Target} {ds : List Surface.Decl}
  {js : List Job} {s s' u u' : Scope} {es fs : List Namespace} {rs ss : List Key} {C D : Policy}

theorem Namespace.lexical_values (ns : Namespace) : ns.lexical.values = ns.values :=
  Lexical.Proofs.values ns

theorem Namespace.lexical_modules (ns : Namespace) (x : String) :
    ns.lexical.modules.lookup x = (ns.modules.lookup x).map Namespace.lexical :=
  Lexical.Proofs.lookup ns x

theorem Namespace.lexical_contains_iff :
    ns.lexical.ContainsModule path m ↔ ∃ n, ns.ContainsModule path n ∧ n.lexical = m :=
  Lexical.Proofs.contains_iff

/-- Includes failure from a value shadowing a module prefix. -/
theorem Namespace.lexical_resolves_iff : ns.lexical.Resolves path k ↔ ns.Resolves path k :=
  Lexical.Proofs.resolves

theorem Namespace.resolves_of_lexical_eq (h : ns.lexical = m.lexical) :
    ns.Resolves path k ↔ m.Resolves path k := by
  rw [← ns.lexical_resolves_iff, h, Namespace.lexical_resolves_iff]

/-- A fixed publication has the same lexical effect under any preceding
promises, signatures and selector metadata. Its validity may differ. -/
theorem Scope.install_lexical (s : Scope) (p : Publication) (d : Surface.DeclNode) :
    let e := Namespace.mk [] (published s.path d p) []
    (s.install p d).requests = s.requests ∧
    (s.install p d).visible.lexical = s.visible.lexical.overlay e ∧
    (s.install p d).exports.lexical = s.exports.lexical.overlay e :=
  Lexical.Proofs.install s p d

namespace Lexical

/-- No planner, expression typing or code generation is required. -/
theorem Block.transport (h : Block C path ns ds es rs) (vis : ImportsAgree path ds ns m) :
    Block C path m ds es rs :=
  Proofs.transport h vis

/-- Both the ordered public contributions and the resolved requests agree. -/
theorem Block.agree (h : Block C path ns ds es rs) (g : Block D path m ds fs ss)
    (vis : ImportsAgree path ds ns m) (same : Agree path ds C D) : es = fs ∧ rs = ss :=
  Proofs.agree (h.transport vis) g same

theorem Ordinary.agree : Agree path ds Ordinary Ordinary :=
  Proofs.ordinary

theorem OrdinaryAt.agree (h : OrdinaryAt path ds C) (g : OrdinaryAt path ds D) : Agree path ds C D :=
  fun site allow a b => Ordinary.agree site allow (h site allow a) (g site allow b)

theorem Block.ordinary (h : Block C path ns ds es rs) (source : OrdinaryAt path ds C) :
    Block Ordinary path ns ds es rs :=
  Proofs.to_ordinary h source

/-- Without a corresponding install job, an active exported binding
can only be a specification or an ordinary definition. -/
theorem Offered.ordinary_of {d vs sites} (h : Offered t js sites path d vs)
    (on : active t d = true)
    (stock : ∀ s span p, s.path = path → Job.install s ⟨span, d⟩ p ∉ js) :
    Ordinary path d vs :=
  Proofs.source h on stock

theorem ordinaryAt_of {sites} (on : ∀ {k d}, Occurs d path ds k → adaptable d = true → active t d = true)
    (stock : ∀ s d p, Job.install s d p ∉ js) : OrdinaryAt path ds (Offered t js sites) :=
  fun site allow h => h.ordinary_of (on site allow) (fun s l p _ => stock s ⟨l, _⟩ p)

/-- The block can use inherited names and still leave this public
spelling untouched. In particular this preserves absence. -/
theorem Block.private_value {x} (h : Block C path ns ds es rs) (silent : Private C path ds x)
    (init : Namespace) : (es.foldl Namespace.overlay init).values.lookup x = init.values.lookup x :=
  Proofs.privacy h silent init

/-- Finite evidence at one spelling, uniform over targets and traces. -/
theorem checkPrivate_sound {x sites} (ok : checkPrivate path ds js x = true) :
    Private (Offered t js sites) path ds x :=
  Proofs.check_private ok

end Lexical

/-- Erase all jobs and typing data from the block rules. The local policy
bounds the adapter choices using the actual jobs. No code premise is needed. -/
theorem Layout.lexical (a : Layout t s ds u js) : Projects (Offered t js none) s ds u :=
  Lexical.Proofs.layout a

theorem Layout.has_trace (a : Layout t s ds u js) : ∃ sites, Trace t s ds u js sites :=
  Lexical.Proofs.has_trace a

/-- Restrict inactive reservations to their actual pre-action scopes. -/
theorem Trace.lexical {sites} (a : Trace t s ds u js sites) : Projects (Offered t js (some sites)) s ds u :=
  Lexical.Proofs.trace a

/-- Look up an export in public contributions alone, latest first.
The fallback is the old *exports*, even if a private open has the name. -/
theorem Lexical.Projects.export_lookup (a : Projects C s ds u) :
    ∃ es rs, Block C s.path s.visible.lexical ds es rs ∧ ∀ x,
      u.exports.values.lookup x = (es.reverse.findSome? fun n => n.values.lookup x).or (s.exports.values.lookup x) := by
  obtain ⟨es, rs, b, e, _⟩ := a
  refine ⟨es, rs, b, fun x => ?_⟩
  rw [← u.exports.lexical_values, e, Namespace.overlay_values, Namespace.lexical_values]

theorem Lexical.Projects.private_value {x} (a : Projects C s ds u) (silent : Private C s.path ds x) :
    u.exports.values.lookup x = s.exports.values.lookup x :=
  Lexical.Proofs.private_value a silent

theorem Lexical.Projects.agree (a : Projects C s ds u) (b : Projects D s' ds u')
    (path : s.path = s'.path) (start : s.exports.lexical = s'.exports.lexical)
    (req : s.requests = s'.requests)
    (visible : ImportsAgree s.path ds s.visible.lexical s'.visible.lexical)
    (offers : Agree s.path ds C D) :
    u.exports.lexical = u'.exports.lexical ∧ u.requests = u'.requests :=
  Lexical.Proofs.agree_projects a b path start req visible offers

/-- The preceding registries may have different orders and unrelated entries.
Compare accessibility and the lexical exports only at module operands in the file. -/
theorem TypedFile.lexical_agree {f reg reg' w w' v v'} (a : TypedFile t reg w f v) (b : TypedFile t' reg' w' f v')
    (imports : ∀ {k d}, Occurs d [a.name] f.decls k → ∀ p ∈ operands d,
      (p.root.val ∈ accessible reg (f.imports.map components) ↔
        p.root.val ∈ accessible reg' (f.imports.map components)) ∧
      (p.root.val ∈ accessible reg (f.imports.map components) →
        (reg.lookup p.root.val).map (·.exports.lexical) = (reg'.lookup p.root.val).map (·.exports.lexical)))
    (offers : Agree [a.name] f.decls (Offered t a.jobs none) (Offered t' b.jobs none)) :
    a.finalScope.exports.lexical = b.finalScope.exports.lexical ∧ a.finalScope.requests = b.finalScope.requests :=
  Lexical.Proofs.agree_file a b imports offers

/-- The exact same public meaning applies to qualified clients of the
finished development. A private name cannot become visible through this
file just because a subsequent file also imports its origin. -/
theorem TypedFile.lexical_resolves_iff {reg reg' f w v files v'} (a : TypedFile t reg w f v)
    (tail : Files t a.register v files reg' v') (nonempty : path ≠ []) :
    (publicNames reg').Resolves (a.name :: path) k ↔ a.finalScope.exports.lexical.Resolves path k :=
  Lexical.Proofs.exported a tail nonempty

/-- Check the original top-level declarations and adapter jobs once.
No later registry can resolve this spelling directly under the file name. -/
theorem TypedFile.private_after {x reg reg' f w v files v'} (a : TypedFile t reg w f v)
    (tail : Files t a.register v files reg' v') (ok : checkPrivate [a.name] f.decls a.jobs x = true) :
    ¬(publicNames reg').Resolves [a.name, x] k :=
  Lexical.Proofs.hidden a tail ok

end Silmaril.Logic.Lem.Elaboration
