module

public import Silmaril.Logic.Lem.Directives.Refactoring.Validate
import Silmaril.Proofs.Logic.Lem.Directives.Refactoring.Observations

/-! # Public observations of a validated Lem refactoring -/

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Relinked
open Elaboration Shallow Lem.Development

variable {t : Surface.Target} {ss ps : Sources} {b : Relinked t ss ps}
  {names : Linker.Output.History} {p : Key}

/-- Every published key has a canonical typed comparison. -/
theorem Validated.published (h : b.Validated names) (hp : p ∈ b.before.files.jobs.flatMap CrossTarget.published) :
    b.Matched p (valueName names p) ∨ b.FamilyMatched p (valueName names p) :=
  (observed b.before hp).imp (h.meanings p) (h.atFamilies p)

/-- A different scheme at a published value refutes validation. -/
theorem Validated.scheme (h : b.Validated names) (hp : p ∈ values b.before) :
    (b.before.world.lookup p).map Sigma.fst = (b.after.world.lookup (valueName names p)).map Sigma.fst := by
  obtain ⟨a, c, l, r⟩ := h.meanings p hp
  simpa only [l, r] using (congrArg (Option.map Sigma.fst) c.left.found).trans
    (congrArg (Option.map Sigma.fst) c.right.found).symm

/-- Every installed numerical family is included in the correspondence.
Its full profile and interpretation at every assignment are preserved. -/
theorem Validated.family (h : b.Validated names) (hp : p ∈ families b.before) :
    Families.Agrees b.before.world b.after.world p (valueName names p) :=
  (h.atFamilies p hp).meaning

/-- Compare arbitrary projections of corresponding published values.
The conclusion is extensional in all type and term arguments. -/
theorem Validated.apply (h : b.Validated names) {s : Core.Scheme} (hp : p ∈ values b.before)
    (x : Value b.before p s) (y : Value b.after (valueName names p) s)
    (l : x.key = p) (r : y.key = valueName names p) : x.apply = y.apply :=
  Proofs.apply h hp x y l r

/-- Named assertions, lemmas and theorems retain their truth, even
when false or universally quantified. -/
theorem Validated.holds (h : b.Validated names)
    (x : NamedObligation b.before p) (y : NamedObligation b.after (claimName names p)) :
    x.Holds ↔ y.Holds :=
  Proofs.holds h x y

/-- A change in either direction at a concrete observation refutes validation. -/
theorem Validated.concrete (h : b.Validated names)
    (x : NamedObligation b.before p) (y : NamedObligation b.after (claimName names p))
    {c : Claim b.before.world} {d : Claim b.after.world}
    (l : x.claim = c.obligation) (r : y.claim = d.obligation) : c.run = d.run := by
  have eq := h.holds x y
  rw [NamedObligation.Holds, NamedObligation.Holds, l, r] at eq
  exact Bool.eq_iff_iff.mpr ((concrete_iff c).symm.trans (eq.trans (concrete_iff d)))

/-- Transfer validity and refutation between the pinned institutions. -/
theorem Validated.entails (h : b.Validated names)
    (x : NamedObligation b.before p) (y : NamedObligation b.after (claimName names p)) :
    (plain.room (adapted b.before)).Entails ∅ x.claim.sentence ↔
      (plain.room (adapted b.after)).Entails ∅ y.claim.sentence :=
  (adapted_sentence b.before _).trans ((h.holds x y).trans (adapted_sentence b.after _).symm)

/-- Replay the parses, preparation and two links in stages. The resulting
pair is exactly the public string entry point's result. -/
theorem link_eq (b : Relinked t ss ps) {profile : Standard.Profile t}
    (prepared : Standard.prepare t b.original.source.inputs (profile := profile) = .ok b.original.prepared)
    (left : linkFilesWith b.original.prepared.rules b.original.prepared.types b.original.prepared.hooks
      b.original.source.inputs = .ok b.before)
    (right : linkFilesWith b.original.prepared.rules b.original.prepared.types b.original.prepared.hooks
      b.processed.inputs = .ok b.after) :
    Refactoring.link t ss ps profile = .ok b :=
  Proofs.link_eq b prepared left right

attribute [local irreducible] Standard.Prepared.rules Standard.Prepared.hooks linkFilesWith

/-- Stage literal-source checks for kernel replay. Each success test
can be reduced separately, without re-lexing the sources. -/
@[expose] def parsed (src : Parsed ss) (dst : Parsed ps) {profile : Standard.Profile t}
    (a : {p // Standard.prepare t src.val (profile := profile) = .ok p})
    (l : (linkFilesWith a.val.rules a.val.types a.val.hooks src.val).toOption.isSome)
    (r : (linkFilesWith a.val.rules a.val.types a.val.hooks dst.val).toOption.isSome) :
    {b : Relinked t ss ps // Refactoring.link t ss ps profile = .ok b} :=
  let pair : Relinked t ss ps := ⟨⟨a.val, src.link a.val.rules a.val.types a.val.hooks l⟩,
    dst.link a.val.rules a.val.types a.val.hooks r⟩
  ⟨pair, pair.link_eq a.property (success _ l).property (success _ r).property⟩

end Silmaril.Logic.Lem.Directives.Refactoring.Relinked
