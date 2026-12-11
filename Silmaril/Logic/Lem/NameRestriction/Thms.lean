module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.NameRestriction.Matches
public import Silmaril.Logic.Lem.NameRestriction.Declarations
import Silmaril.Proofs.Logic.Lem.NameRestriction.Sections

/-! # Name sections in every admitted datatype declaration -/

public section
namespace Silmaril.Logic.Lem
open Datatype.Source

theorem Datatype.Source.DeclaresAll.supportedSection {k E ds F} (h : DeclaresAll k E ds F) :
    ∀ d ∈ ds, SupportedSection d :=
  NameRestriction.Proofs.declared_sections h

/-- Covers nested modules, continuations and the two special opaque import paths. -/
theorem Standard.Linked.supportedSection {t ss k ds} (a : Standard.Linked t ss)
    (src : Elaboration.InSources a.source.inputs k (.types ds)) :
    ∀ d ∈ ds, SupportedSection d :=
  NameRestriction.Proofs.sections a src

end Silmaril.Logic.Lem

namespace Silmaril.Logic.Lem.Standard
open Elaboration NameRestriction

/-- If this client sees the defining file, its checked code respects the
rule on the canonical head, regardless of aliases and re-exports. -/
theorem Linked.client_checked {t ss} (a : Linked t ss) {f x k ds d label pat r}
    (file : f ∈ a.source.inputs) (named : moduleName f = some x)
    (src : Occurs (.types ds) [x] f.decls k) (mem : d ∈ ds)
    (sectionEq : d.nameSection = some (label, pat))
    (parsed : rule? pat = some r) (nontrivial : r ≠ .begins [])
    {g v} (client : TypedFile a.prepared.rules.target a.development.exports a.development.world g v)
    (visible : x ∈ accessible a.development.exports (g.imports.map components)) :
    let rs := nameRules a.development.exports g client.jobs
    (k ++ [d.name.val], r) ∈ rs ∧ CodeOK rs client.code := by
  obtain ⟨i, hi, h⟩ := registered a.development.files (a.development.perm.mem_iff.mp file) named
    src mem sectionEq parsed nontrivial
  exact ⟨imported hi visible h, file_checked client (imported hi visible h)⟩

end Silmaril.Logic.Lem.Standard
