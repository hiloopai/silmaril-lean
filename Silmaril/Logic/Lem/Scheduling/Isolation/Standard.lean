module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Chains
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

variable {u : World} {px py : Key} {s : Core.Scheme}

/-- Compare the complete value functions at the same canonical key. Their types
depend on the prepared carriers, which both continuations inherit from the imports. -/
theorem linkAfter_value_heq (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r)
    (chain : Shared a.development.world b.development.files.jobs b.development.world c.development.world u)
    (x : Shallow.Value b.development px s) (y : Shallow.Value c.development py s) (key : x.key = y.key)
    {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    HEq x.apply y.apply :=
  Scheduling.Isolation.Proofs.standard_value ok ok' parsed ind perm chain x y key found

/-- Concrete lookup after arbitrary allocation of an ordinary chain of local definitions. -/
theorem linkAfter_shared_run_eq (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r)
    (chain : Shared a.development.world b.development.files.jobs b.development.world c.development.world u)
    (un : UniqueJob b.development.files.jobs k)
    (x : Shallow.NamedClaim b.development k) (y : Shallow.NamedClaim c.development k)
    (det : Determined u x.claim.job) (p₁ : Ordinary x.claim) (p₂ : Ordinary y.claim) :
    x.claim.run = y.claim.run :=
  Scheduling.Isolation.Proofs.standard_shared_run ok ok' parsed ind perm chain un x y det p₁ p₂

end Silmaril.Logic.Lem.Standard
