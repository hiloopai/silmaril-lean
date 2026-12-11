module

public import Silmaril.Logic.Lem.Shallow.Reading
public import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Read
import all Silmaril.Logic.Lem.Shallow.Reading
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

/-! # Import public bodies and use the matched source goals of a Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration Reconstruction Whole

open Expression.Read in
/-- Read the original definition job, retaining the requested public spelling.
Use the upstream reader's type and binder recovery for unsigned definitions. -/
def publicBody? {t ss} (d : Standard.Linked t ss) (path : Key) (fuel := 64) :
    Option (Σ sig, Combined.Certificate d path sig) := do
  let some k := ((publicNames d.development.exports).resolve default path).toOption | none
  d.development.files.jobs.attach.findSome? fun
    | ⟨.definition name _ _ _, mem⟩ => do
      if e : name = k.val then
        let some ⟨sig, u, eq⟩ := Combined.job? d mem fuel | none
        have key : u.value.key = k.val := (Job.definition.inj eq).1.trans e
        let v : Value d.development path sig.scheme :=
          ⟨u.value.key, key.symm ▸ k.property, u.value.symbol, u.value.found⟩
        return ⟨sig, ⟨v, u.ns, u.spec, u.rhs, u.job, u.signature, u.available, u.result⟩⟩
      else none
    | _ => none

/-- Read the exact saved public body with all Combined expression profiles. -/
scoped macro "lem_public% " d:term:max key:term:max sig:term:max : term =>
  `((Expression.Read.Combined.public? $d $key $sig 64).get (by lem_rfl))

scoped macro "lem_public% " d:term:max key:term:max : term =>
  `(((publicBody? $d $key).get (by lem_rfl)).2)

/-- Recover the ordered telescope from the installation, before later instances. -/
def qualifiedHeader? {t ss} (d : Standard.Linked t ss) (key : Key) :
    Option (Σ sig : Elaboration.Signature, List (Classes.Requirement sig.params.length)) := do
  let k ← ((publicNames d.development.exports).resolve default key).toOption
  let some a := CrossTarget.Scheduled.origin? (CrossTarget.Spine.standard d) k.val | none
  let some i := a.input? | none
  if h : a.q.plain.arity = i.params.length then
    let sig : Elaboration.Signature := ⟨i.params, h ▸ a.q.plain.body⟩
    return ⟨sig, h ▸ a.q.needs⟩
  else none

def importQualified {t ss} (d : Standard.Linked t ss) (key : Key)
    (spec : Σ sig : Elaboration.Signature, List (Classes.Requirement sig.params.length))
    (h : (Classes.Reconstruction.Linked.definition? (CrossTarget.Spine.standard d) key spec.1 spec.2 64).isSome) :=
  (Classes.Reconstruction.Linked.definition? (CrossTarget.Spine.standard d) key spec.1 spec.2 64).get h

/-- Check the supplied header and ordered class requirements in the preceding world. -/
scoped macro "lem_public% " d:term:max key:term:max sig:term:max " with " needs:term:max : term =>
  `(importQualified $d $key ⟨$sig, $needs⟩ (by lem_rfl))

scoped macro "lem_qualified% " d:term:max key:term:max : term =>
  `(importQualified $d $key ((qualifiedHeader? $d $key).get (by lem_rfl)) (by lem_rfl))

/-- Instantiate at the supplied type assignment and expected Lean type.
Both conversions are equalities checked by the kernel. -/
scoped macro "lem_native% " value:term:max δ:term:max : term =>
  `(cast (by lem_rfl) (Value.apply $value (cast (by lem_rfl) $δ)))

variable {t : Surface.Target} {ss : Sources} {P : Profile} {A : Alignment P}

open Expression.Read in
def readMatrix (d : Standard.Linked t ss) {k} (q : NamedObligation d.development k)
    (ok : (Combined.goal? d q.claim 64).isSome) : Combined.Goal d q.claim :=
  (Combined.goal? d q.claim 64).get ok

/-- Read the original universally closed matrix before later installations. -/
scoped macro "lem_matrix% " d:term:max q:term:max : term =>
  `(readMatrix $d $q (by lem_rfl))

/-- A single witness for all the actual jobs, indexed by the parsed batch. -/
structure Matched (d : Standard.Linked t ss) (A : Alignment P) where
  tree : BatchTree P d.prepared.rules.target d.source.inputs (eraseBuild d.development)
  agrees : tree.Matches A

/-- Keep the actual expression readings when projecting a checked batch. -/
noncomputable def Matched.ofCertificate (d : Standard.Linked t ss)
    {r : ReaderAt A (some d.prepared.rules) d.prepared.types} (u : Whole.Certificate r d.development) :
    Matched d A := ⟨u.tree, u.matches⟩

/-- For clients with an existing proof-only check of the whole batch. -/
noncomputable def readWhole (d : Standard.Linked t ss) (r : ReaderAt A (some d.prepared.rules) d.prepared.types)
    (h : (r.files? d.development.files rfl rfl).isSome) : Matched d A :=
  Matched.ofCertificate d (r.certificate d.development rfl rfl h)

/-- Retain the executable readings without choosing a batch or any installation trees. -/
scoped macro "lem_certificate% " d:term:max : term =>
  `((readLinked? $d 64).get (by as_aux_lemma => lem_rfl))

scoped macro "lem_certificate% " d:term:max " using " r:term:max : term =>
  `((ReaderAt.readBuild? $r (Standard.Linked.development $d) rfl rfl).get (by as_aux_lemma => lem_rfl))

scoped macro "lem_whole% " d:term:max " using " r:term:max : term =>
  `(Matched.ofCertificate $d (lem_certificate% $d using $r))

open Expression.Read.Combined

/-- Interpret all expression jobs in their lexical worlds. The caller supplies
the contracts for installations at the prepared carriers. -/
scoped macro "lem_whole% " d:term:max " with " installs:term:max : term =>
  `(lem_whole% $d using (Guarded.reader (Standard.Linked.prepared $d) $installs 64))

/-- Use the shared Standard installation bundle and its guarded expression reader. -/
scoped macro "lem_whole% " d:term:max : term =>
  `(Matched.ofCertificate $d (lem_certificate% $d))

namespace Matched
variable {d : Standard.Linked t ss} (m : Matched d A) {k : Key}

include m in
theorem ready : ChainReady A (eraseFiles d.development.files) :=
  (build_ready_iff d.development).mpr ⟨m.tree, m.agrees⟩

/-- The public definition's exact scoped job occurs in the original schedule. -/
theorem public_site {sig} (u : Expression.Read.Combined.Certificate d k sig) :
    ∃ decl, (decl, Job.definition u.value.key u.ns u.spec u.rhs) ∈ ChainTree.schedule _ m.tree.files := by
  have eq := (ChainTree.jobs_eq _ m.tree.files).trans (jobs_eraseFiles d.development.files)
  obtain ⟨⟨decl, j⟩, h, rfl⟩ := List.mem_map.mp (eq.symm ▸ u.job)
  exact ⟨decl, h⟩

def goal? (key : Key) : Option (GoalTree A d.development.world) :=
  (goals d.development m.tree m.agrees).find? fun x => x.claim.key == key

/-- Same first hit, including when the source repeats a claim name. -/
theorem lookup (key : Key) : (m.goal? key).map GoalTree.claim = d.development.obligation? key := by
  unfold Build.obligation?
  rw [← goals_eq d.development m.tree m.agrees, List.find?_map]
  rfl

variable (q : NamedObligation d.development k)

def goal : GoalTree A d.development.world :=
  (m.goal? k).get (by rw [← Option.isSome_map (f := GoalTree.claim), m.lookup, q.found]; rfl)

theorem goal_eq : (m.goal q).claim = q.claim :=
  Option.some.inj ((congrArg (Option.map GoalTree.claim) (Option.some_get _)).trans ((m.lookup k).trans q.found))

/-- Transfer a shallow proof to the very tree from the whole batch, or conversely.
A custom alignment must justify its local forms at the claim's origin. -/
theorem goal_iff (μ : (m.goal q).Meaning (m.goal q).claim.origin.types)
    (law : (m.goal q).Realized (Development.runtime (m.goal q).claim.origin) μ) :
    q.Holds ↔ (m.goal q).Holds (Development.runtime (m.goal q).claim.origin) μ :=
  ((holds_origin q.claim).trans (congrArg originHolds (m.goal_eq q).symm)).to_iff.trans
    ((m.goal q).origin_iff (Development.runtime (m.goal q).claim.origin) μ law)

variable {C : Contract} {L : Contract.Law C} (a : Matched d (Guarded.alignment d.prepared L))

variable (x : GoalTree (Guarded.alignment d.prepared L) d.development.world)

private theorem realized : x.Realized (Development.runtime x.claim.origin) (Guarded.goalMeaning x) :=
  Guarded.goalRealized x (by rw [d.development.files.extension.rules_eq]; rfl)

def SourceHolds : Prop :=
  (a.goal q).Holds (Development.runtime (a.goal q).claim.origin) (Guarded.goalMeaning (a.goal q))

theorem source_iff : a.SourceHolds q ↔ q.Holds := (a.goal_iff q _ (realized _)).symm

/-- Truth of all the selected source trees, including repeated names, is
equivalent to truth of the three complete internal compilations. -/
theorem targets_iff : TargetsHold d.development ↔
    ∀ u ∈ goals d.development a.tree a.agrees, u.Holds (Development.runtime u.claim.origin) (Guarded.goalMeaning u) := by
  rw [Shallow.targets_iff, ← goals_eq d.development a.tree a.agrees, List.forall_mem_map]
  exact forall_congr' fun u => imp_congr_right fun _ =>
    u.origin_iff (Development.runtime u.claim.origin) (Guarded.goalMeaning u) (realized u)

open Expression.Read in
/-- The independently computed matrix and the tree from the batch denote
the same closed proposition. No uniqueness of intrinsic trees is needed. -/
theorem matrix_iff (u : Combined.Goal d q.claim) :
    a.SourceHolds q ↔ ∀ δ ρ, Combined.Goal.value u δ ρ = true :=
  (a.source_iff q).trans (Combined.Goal.holds_iff u)

end Matched
end Silmaril.Logic.Lem.Shallow
