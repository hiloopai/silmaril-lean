module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Thms
public import Silmaril.Logic.Lem.Standard.Defs

import Silmaril.Proofs.Logic.Lem.Scheduling.Isolation.Standard

/-! # Independent Lem sources appended to a common Standard development -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation
open Surface (File)

/-- Two successful parses of permutations are permutations of located files. -/
theorem parsed_perm {l r : Sources} (h : l.Perm r) {fs gs}
    (ok : parseSources l = .ok fs) (ok' : parseSources r = .ok gs) : fs.Perm gs :=
  Proofs.parsed_perm h ok ok'

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation

namespace Silmaril.Logic.Lem.Standard
open Elaboration Elaboration.Scheduling.Isolation
open Surface (File)

variable {t : Surface.Target} {ss l r : Sources} {a : Standard.Linked t ss}
    {b : Standard.Linked t (ss ++ l)} {c : Standard.Linked t (ss ++ r)}
    {xs : List File} {k : Key}

/-- Reordering independent sources preserves all jobs, including their captured namespaces. -/
theorem linkAfter_jobs_perm (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r) :
    b.development.files.jobs.Perm c.development.files.jobs :=
  Scheduling.Isolation.Proofs.standard_jobs ok ok' parsed ind perm

/-- Equality of runtime observations at an unambiguous concrete claim key.
The earlier imports must suffice for rigid inference. Both actual lowerings must resolve. -/
theorem linkAfter_run_eq (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r)
    (un : UniqueJob b.development.files.jobs k)
    (h : Shallow.NamedClaim b.development k) (g : Shallow.NamedClaim c.development k)
    (det : Determined a.development.world h.claim.job) (p₁ : Ordinary h.claim) (p₂ : Ordinary g.claim) :
    h.claim.run = g.claim.run :=
  Scheduling.Isolation.Proofs.standard_run ok ok' parsed ind perm un h g det p₁ p₂

end Silmaril.Logic.Lem.Standard
