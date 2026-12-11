module

public import Silmaril.Logic.Lem.Shallow.Reading
public import Silmaril.Logic.Lem.Shallow.Checkpoint.Thms
public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Link
public import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Read
import all Silmaril.Logic.Lem.Shallow.Reading
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

/-! # Import public bodies and use the matched source goals of a checked link -/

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

variable {reg : Registry} {w : World} {fs : List Surface.File}

/-- A single witness for the actual history, including builds over checked imports. -/
structure MatchedBuild (b : Build t reg w fs) (A : Alignment P) where
  tree : BatchTree P t fs (eraseBuild b)
  agrees : tree.Matches A

/-- Standard specialization. The separate namespace lets field notation unfold
the abbreviation while keeping qualified names such as `Matched.lookup`. -/
abbrev MatchedBuild.Matched (d : Standard.Linked t ss) (A : Alignment P) :=
  MatchedBuild d.development A

export MatchedBuild (Matched)

/-- Keep the actual expression readings at any policy and initial world. -/
noncomputable def MatchedBuild.ofCertificate {b : Build t reg w fs} {rules D}
    {r : ReaderAt A rules D} (u : Whole.Certificate r b) : MatchedBuild b A :=
  ⟨u.tree, u.matches⟩

noncomputable def Matched.ofCertificate (d : Standard.Linked t ss)
    {r : ReaderAt A (some d.prepared.rules) d.prepared.types} (u : Whole.Certificate r d.development) :
    Matched d A := MatchedBuild.ofCertificate u

/-- For clients with an existing proof-only check of the whole batch. -/
noncomputable def readWhole (d : Standard.Linked t ss) (r : ReaderAt A (some d.prepared.rules) d.prepared.types)
    (h : (r.files? d.development.files rfl rfl).isSome) : Matched d A :=
  Matched.ofCertificate d (r.certificate d.development rfl rfl h)

/-- Retain the executable readings without choosing a batch or any installation trees. -/
scoped macro "lem_certificate% " d:term:max : term =>
  `((readLinked? $d 64).get (by as_aux_lemma => lem_rfl))

scoped macro "lem_certificate% " d:term:max " using " r:term:max : term =>
  `((ReaderAt.readBuild? $r ($d).development rfl rfl).get (by as_aux_lemma => lem_rfl))

scoped macro "lem_whole% " d:term:max " using " r:term:max : term =>
  `(MatchedBuild.ofCertificate (lem_certificate% $d using $r))

open Expression.Read.Combined

/-- Interpret all expression jobs in their lexical worlds. The caller supplies
the contracts for installations at the prepared carriers. -/
scoped macro "lem_whole% " d:term:max " with " installs:term:max : term =>
  `(lem_whole% $d using (Guarded.reader (Standard.Linked.prepared $d) $installs 64))

/-- Use the shared Standard installation bundle and its guarded expression reader. -/
scoped macro "lem_whole% " d:term:max : term =>
  `(Matched.ofCertificate $d (lem_certificate% $d))

namespace MatchedBuild
variable {b : Build t reg w fs} (m : MatchedBuild b A) {k : Key}

include m in
theorem ready : ChainReady A (eraseFiles b.files) :=
  (build_ready_iff b).mpr ⟨m.tree, m.agrees⟩

/-- The public definition's exact scoped job occurs in the original schedule. -/
theorem public_site {sig X code ok} (u : Expression.Read.Definition b k sig (X := X) code ok) :
    ∃ decl, (decl, Job.definition u.value.key u.ns u.spec u.rhs) ∈ ChainTree.schedule _ m.tree.files := by
  have eq := (ChainTree.jobs_eq _ m.tree.files).trans (jobs_eraseFiles b.files)
  obtain ⟨⟨decl, j⟩, h, rfl⟩ := List.mem_map.mp (eq.symm ▸ u.job)
  exact ⟨decl, h⟩

def goal? (key : Key) : Option (GoalTree A b.world) :=
  (goals b m.tree m.agrees).find? fun x => x.claim.key == key

/-- Same first hit, including when the source repeats a claim name. -/
theorem lookup (key : Key) : (m.goal? key).map GoalTree.claim = b.obligation? key := by
  unfold Build.obligation?
  rw [← goals_eq b m.tree m.agrees, List.find?_map]
  rfl

variable (q : NamedObligation b k)

def goal : GoalTree A b.world :=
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

variable {t' : Surface.Target} {p : Standard.Prepared t'} {C : Contract} {L : Contract.Law C}
  (a : MatchedBuild b (Guarded.alignment p L))

def SourceHolds : Prop :=
  (a.goal q).Holds (Development.runtime (a.goal q).claim.origin) (Guarded.goalMeaning (a.goal q))

theorem source_iff (on : w.rules.isSome := by rfl) : a.SourceHolds q ↔ q.Holds :=
  (a.goal_iff q _ (Guarded.goalRealized _ (b.files.extension.rules_eq.symm ▸ on))).symm

/-- Truth of all the selected source trees, including repeated names, is
equivalent to truth of the three complete internal compilations. -/
theorem targets_iff (on : w.rules.isSome := by rfl) : TargetsHold b ↔
    ∀ u ∈ goals b a.tree a.agrees, u.Holds (Development.runtime u.claim.origin) (Guarded.goalMeaning u) := by
  rw [Shallow.targets_iff, ← goals_eq b a.tree a.agrees, List.forall_mem_map]
  exact forall_congr' fun u => imp_congr_right fun _ =>
    u.origin_iff _ _ (Guarded.goalRealized u (b.files.extension.rules_eq.symm ▸ on))

open Expression.Read in
/-- The independently computed matrix and the tree from the batch denote
the same closed proposition. No uniqueness of intrinsic trees is needed. -/
theorem matrix_iff {d : Standard.Linked t ss} (a : Matched d (Guarded.alignment d.prepared L))
    (q : NamedObligation d.development k) (u : Combined.Goal d q.claim) :
    a.SourceHolds q ↔ ∀ δ ρ, Combined.Goal.value u δ ρ = true :=
  (a.source_iff q).trans (Combined.Goal.holds_iff u)

end MatchedBuild

namespace Matched
export MatchedBuild (mk tree agrees ready public_site goal? lookup goal goal_eq goal_iff SourceHolds source_iff
  targets_iff matrix_iff)
end Matched

/-- Link only the new literal files. The property is the exact continuation
equation, including validation of imports and the final registry. -/
scoped macro "lem_suffix% " imports:term:max files:term:max hooks:term:max : term =>
  `((success (Directives.Refactoring.Imports.suffix $hooks ($imports).development ($files).val)
    (by as_aux_lemma => lem_rfl)).val)

variable {gs : List Surface.File} {b : Build t reg w fs} {c : Build t b.exports b.world gs}

/-- Splice the two trees at the exact registry and world boundary. No
reader or instance search is run on either set of saved trees. -/
def MatchedBuild.append (x : MatchedBuild b A) (y : MatchedBuild c A) : MatchedBuild (b.append c) A :=
  let z : {u : BatchTree P t (fs ++ gs) (eraseBuild (b.append c)) // u.Matches A} :=
    (eraseBuild_append b c).symm ▸ ⟨x.tree.append y.tree, (BatchTree.matches_append _ _).mpr ⟨x.agrees, y.agrees⟩⟩
  ⟨z.val, z.property⟩

/-- Acquire only the new readings on the prefix's policy and carriers. -/
scoped macro "lem_certificate% " tail:term:max " after " imports:term:max " using " r:term:max : term =>
  `((ReaderAt.readBuild? $r $tail ($imports).development.files.extension.rules_eq
      ($imports).development.files.extension.types_eq).get (by as_aux_lemma => lem_rfl))

private theorem views_append {mid out u v} (a : Files t reg w fs mid u) (z : Files t mid u gs out v) :
    (a.append z).obligations.map ClaimView.of = a.obligations.map ClaimView.of ++ z.obligations.map ClaimView.of := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [Files.append, Files.obligations, List.map_append, List.map_map, ih, List.append_assoc]; rfl

/-- Each lexical proposition is unchanged, even if a final search would
select another instance. Neither half may omit a repeated claim. -/
theorem TargetsHold.append_iff (b : Build t reg w fs) (c : Build t b.exports b.world gs) :
    TargetsHold (b.append c) ↔ TargetsHold b ∧ TargetsHold c := by
  have h := congrArg (fun xs => ∀ x ∈ xs, x.statement) (views_append b.files c.files)
  simp only [List.forall_mem_append, List.forall_mem_map, ClaimView.of] at h
  rw [targets_iff, targets_iff, targets_iff]; exact h.to_iff

private theorem lookup_all (b : Build t reg w fs) (key : Key) :
    proposition? b key = ClaimView.lookup (b.obligations.map ClaimView.of) key := by
  simpa [views] using views_lookup (b := b) (key := key) (fun _ => true) (fun _ _ => rfl)

/-- Reuse a named lookup and its proof. A later occurrence cannot
replace the first one. No distinctness or instance stability is required. -/
theorem proposition?_append (b : Build t reg w fs) (c : Build t b.exports b.world gs) (key : Key) :
    proposition? (b.append c) key = (proposition? b key).or (proposition? c key) := by
  rw [lookup_all, lookup_all, lookup_all]
  simp only [Build.obligations, Build.append, views_append, ClaimView.lookup, List.find?_append, Option.map_or]

/-- Import just one proof, even if other goals in the prefix are open. -/
theorem NamedObligation.append_eq {k} (q : NamedObligation b k) (c : Build t b.exports b.world gs) :
    proposition? (b.append c) k = some q.Holds := by
  rw [proposition?_append, proposition?, q.found]; rfl

variable {more : Sources} {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D}
  (p : Parsed more) (d : SourceDevelopmentWith r D ss)
  (z : {c : Build r.target d.development.exports d.development.world p.val //
    linkAfter hooks d.development p.val = .ok (d.development.append c)})

/-- Keep the split history available for further imports. -/
def Parsed.appendBuild : SourceDevelopmentWith r D (ss ++ more) :=
  let inputs := Parsed.append ⟨d.inputs, d.parsed⟩ p
  ⟨inputs.val, inputs.property, d.development.append z.val⟩

private theorem source_check :
    linkSourcesWith r D hooks ss = .ok d ↔ linkFilesWith r D hooks d.inputs = .ok d.development := by
  unfold linkSourcesWith; split
  · rename_i e eq; cases eq.symm.trans d.parsed
  · rename_i xs eq; cases Except.ok.inj (eq.symm.trans d.parsed)
    cases linkFilesWith r D hooks d.inputs <;> cases d <;> simp [bind, Except.bind, pure, Except.pure]

/-- With the same hooks, the continuation is the one-shot source link
of the concatenated inputs. The prefix equation can remain opaque. -/
theorem Parsed.appendBuild_ok (pre : linkSourcesWith r D hooks ss = .ok d) :
    linkSourcesWith r D hooks (ss ++ more) = .ok (p.appendBuild d z) :=
  (source_check _).mpr (Checkpoint.append_ok ((source_check d).mp pre) z.property)

end Silmaril.Logic.Lem.Shallow
