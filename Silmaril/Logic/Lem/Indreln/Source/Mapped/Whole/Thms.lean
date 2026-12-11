module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped.Whole

/-! # Coverage of every operand at a mapped relation installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage
open Core Reconstruction
open Elaboration (World Scope Extension Publication CheckedInstallation)

variable {w v : World} {s : Scope} {ts : Surface.Targets} {rs : List Surface.Relation}
  {cs : List Surface.Rule} {p : Publication} {t : Surface.Target} {level : String → Nat}
  {span : Surface.Span} {d : Surface.Decl} {r : Elaboration.Rules}

namespace Site
variable {f : Extension w v} (u : Site t level f s ts rs cs p) (src : d.val = .relations ts rs cs)

theorem matched : law t level (u.installation src) := ⟨ts, rs, cs, src, u, rfl⟩

include u src in
theorem covered : Whole.Covered (contract t level) f s d p :=
  (Whole.covered_iff f).mpr ⟨u.installation src⟩

/-- Compare across the frame and source-position equalities. Only the
indices changed, and every row/column occurs once by `locate_bijective`. -/
theorem tree_at (i : Fin (Whole.operands d.val).length) :
    let x := u.installation src
    let col := u.group.clauseTrees (Source.Coverage.locate src i)
    x.plan i = .single col.1 ∧ HEq (x.trees i ()) col.2 :=
  Proofs.tree_at u src i

/-- Every member has a premise slot for a rule concluding in it.
This is syntactic coverage. The rule might have no satisfying inputs. -/
theorem member_slot (j : Fin rs.length) :
    ∃ i k, Source.Coverage.locate src i = ⟨k, none⟩ ∧ (u.group.clauses k).head.rel = j :=
  Proofs.member_slot u src j

include u src in
theorem populated : 0 < (Whole.operands d.val).length := by
  obtain ⟨i, _⟩ := u.member_slot src ⟨0, u.group.wf.1⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

/-- No additional primitive-law assumption at an active installation.
Use with `Body.tree_holds`, `Represents.predicate_derives` and `checker_derives`. -/
theorem laws : Laws (c := u.group.ctx) (runtimeMeaning u.group.ctx) := Proofs.laws u

variable {z : World} (later : Extension v z)

theorem earlier : Hom.left.comp u.embed = (Source.Coverage.transport u.same.symm).comp f.hom := rfl

/-- This single map preserves the earlier runtime, the predicates,
the constructors and the requested checkers, including across imports. -/
theorem reduct :
    letI := u.world.types
    (z.runtimeAt (later.types_eq.trans u.types)).reduct (u.embed.comp later.hom) =
      u.world.runtime.sum (u.group.model u.full u.codecs) :=
  Proofs.reduct u later

theorem canonical (x : Elaboration.Entry u.group.fragment) :
    z.lookup (s.key (u.group.spelling x)) = some (x.map (Hom.right.comp (u.embed.comp later.hom))) :=
  later.lookup (u.represents.choose_spec.choose_spec.2 x)

/-- Both sides refer to the resolution for the chosen operands. -/
theorem accepts_iff (x : Fact u.world.types u.group.sig Fin.elim0) :
    u.accepts later x = true ↔ Semantics.SOS.Derives (u.group.ground (runtimeMeaning u.group.ctx)) x :=
  Proofs.accepts_iff u later x

/-- Unfold the installed predicate into the original rules. The
premise uses that same predicate at every recursive call and row. -/
theorem unfolds (x : Fact u.world.types u.group.sig Fin.elim0) :
    letI := u.world.types
    let g := u.group
    let h : Meaning g.ctx := runtimeMeaning g.ctx
    u.accepts later x = true ↔
      ∃ k ρ, ((g.clauses k).body.tree g.lib).denote u.world.runtime Fin.elim0
        (interpret (c := g.ctx) h (u.accepts later)) ρ = true ∧
        (g.clauses k).conclusion.fact u.world.runtime Fin.elim0 h ρ = x := by
  dsimp only; rw [← Proofs.immediate]
  simp_rw [accepts_iff]
  rw [Semantics.SOS.immediate_derives]

end Site

/-- At the selected target, matching this contract is equivalent to
the original mapped policy, including publication and interpretation. -/
theorem aligned_iff (f : Extension w v) (active : w.rules.map Elaboration.Rules.target = some t) :
    (∃ x : Whole.Installation (contract t level) f s d p, law t level x) ↔
      (policy t level).declaration w.frame s d p v.frame :=
  Proofs.aligned_iff f active

theorem covered_iff (f : Extension w v) (active : w.rules.map Elaboration.Rules.target = some t) :
    Whole.Covered (contract t level) f s d p ↔ (policy t level).declaration w.frame s d p v.frame := by
  rw [← aligned_iff f active, Whole.covered_iff]
  exact ⟨fun ⟨x⟩ => let ⟨_, _, _, src, u, _⟩ := x.authorized; ⟨u.installation src, u.matched src⟩,
    fun ⟨x, _⟩ => ⟨x⟩⟩

/-- Explicit mapped justification works even if the one-sided detector
does not flag the site. -/
theorem site (f : Extension w v) (active : w.rules.map Elaboration.Rules.target = some t)
    (h : (policy t level).declaration w.frame s ⟨span, .relations ts rs cs⟩ p v.frame) :
    Nonempty (Site t level f s ts rs cs p) :=
  Proofs.site f active h

/-- In the combined profile a nested occurrence excludes the ordinary
policy. Keep the exact extension chosen for this job. -/
theorem nested (own : Adapter.OwnsRelations r) (hit : hasNested rs cs)
    (f : Extension w v) (hr : w.rules = some ((policy r.target level).union r rfl))
    (h : Authorized w v s ⟨span, .relations ts rs cs⟩ p) :
    Nonempty (Site r.target level f s ts rs cs p) :=
  Proofs.nested own hit f hr h

theorem certificate (own : Adapter.OwnsRelations r) (hit : hasNested rs cs)
    (hr : w.rules = some ((policy r.target level).union r rfl))
    (job : CheckedInstallation w s ⟨span, .relations ts rs cs⟩ p) :
    ∃ x : Whole.Installation (contract r.target level) job.extension s ⟨span, .relations ts rs cs⟩ p,
      law r.target level x := by
  obtain ⟨u⟩ := nested own hit job.extension hr job.justified
  exact ⟨u.installation rfl, u.matched rfl⟩

/-- A composable reader for the nested cases. It inspects the original
syntax and the justification already issued by the linker. -/
def reader (own : Adapter.OwnsRelations r) (level : String → Nat) :
    Whole.Reader (alignment r.target level) (some ((policy r.target level).union r rfl)) where
  expression := (Whole.Reader.ordinary (some ((policy r.target level).union r rfl))).expression
  install {_ _ d _} hr job :=
    match d, job with
    | ⟨_, .relations _ ms rules⟩, i =>
      if h : hasNested ms rules then some ⟨certificate own h hr i⟩ else none
    | _, _ => none

theorem reader_accepts (own : Adapter.OwnsRelations r)
    (hr : w.rules = some ((policy r.target level).union r rfl))
    (job : CheckedInstallation w s ⟨span, .relations ts rs cs⟩ p) :
    ((reader own level).install hr job).isSome = hasNested rs cs := by
  simp only [reader]
  split <;> simp_all

/-- Every justified group has a resolution on one side of the union.
The same side supplies both the plan and its matching trees. -/
theorem ready (own : Adapter.OwnsRelations r) (f : Extension w v)
    (hr : w.rules = some ((policy r.target level).union r rfl))
    (h : Authorized w v s ⟨span, .relations ts rs cs⟩ p) :
    ∃ x : Whole.Installation (Whole.Contract.union (contract r.target level) Source.Coverage.contract)
      f s ⟨span, .relations ts rs cs⟩ p, Whole.Contract.Law.union (law r.target level) Source.Coverage.law x :=
  Proofs.ready own f hr h

/-- At a detected nested site, *every* matched union installation has
exactly the mapped trees. No assumption of disjoint profiles elsewhere. -/
theorem nested_matches (hit : hasNested rs cs) (on : w.rules = some r)
    {f : Extension w v} (x : Whole.Installation (Whole.Contract.union (contract t level) Source.Coverage.contract)
      f s ⟨span, .relations ts rs cs⟩ p) :
    Whole.Contract.Law.union (law t level) Source.Coverage.law x ↔
      ∃ u : Site t level f s ts rs cs p, (u.installation rfl).left = x :=
  Proofs.nested_matches hit on x

/-- Without a nested hit the policy does not single out a branch.
This reader preserves the disjunction while accepting every relation job. -/
def combined (own : Adapter.OwnsRelations r) (level : String → Nat) :
    Whole.Reader ((alignment r.target level).union Source.Coverage.law)
      (some ((policy r.target level).union r rfl)) where
  expression := (reader own level).expression
  install {_ _ d _} hr job :=
    match d, job with
    | ⟨_, .relations ..⟩, i => some ⟨ready own i.extension hr i.justified⟩
    | _, _ => none

/-- An active nested group, including an imported one, has a matched
site in the actual schedule. Its keys keep their interpretation in the
final world. `Site.tree_at` identifies each of the chosen trees. -/
theorem source_nested (own : Adapter.OwnsRelations r) {D inputs path}
    (b : Elaboration.DevelopmentWith ((policy r.target level).union r rfl) D inputs)
    (src : Elaboration.InSources inputs path (.relations ts rs cs))
    (on : Elaboration.selected r.target ts) (hit : hasNested rs cs) :
    ∃ (s : Scope) (l : Surface.Span) (p : Publication) (w : World)
      (j : Elaboration.CheckedInstallation w s ⟨l, .relations ts rs cs⟩ p)
      (u : Site r.target level j.extension s ts rs cs p),
      s.path = path ∧ Elaboration.Job.install s ⟨l, .relations ts rs cs⟩ p ∈ b.files.jobs ∧
        Nonempty (Extension j.world b.world) ∧ Represents u.group u.full u.codecs b.world.frame :=
  Proofs.source_nested own b src on hit

/-- Every original operand survives batching in its original order. -/
theorem operands_eq {file : Surface.File} (a : Chain.Run file) :
    Whole.operands a.declaration.val = a.groups.flatMap (fun d => Whole.operands d.val) :=
  Proofs.operands a

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage
