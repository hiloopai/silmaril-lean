module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Tree.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Coverage.Installation

/-! # Whole-source alignment and the installed predicate assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage
open Core Reconstruction
open Elaboration (Scope Frame World Rules Entry Publication Extension)

variable {w v u : World} {s : Scope} {d : Surface.Decl} {p : Publication} {r : Rules}
  (f : Extension w v)

theorem evidence_iff (on : w.rules = some r) :
    Nonempty (Evidence w v s d p) ↔ Adapter.Justified r.target w.frame s d p v.frame :=
  Proofs.evidence_iff on

/-- An exact installation exists precisely for a batch admitted by
the direct relation policy at these two frames. -/
theorem aligned_iff (on : w.rules = some r) :
    (∃ x : Whole.Installation contract f s d p, law x) ↔ Adapter.Justified r.target w.frame s d p v.frame := by
  rw [← evidence_iff on]
  exact ⟨fun ⟨_, a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨a.installation f, a, rfl⟩⟩

theorem covered_iff (on : w.rules = some r) :
    Whole.Covered contract f s d p ↔ Adapter.Justified r.target w.frame s d p v.frame := by
  rw [Whole.covered_iff, ← evidence_iff on]
  exact ⟨fun ⟨x⟩ => let ⟨a, _⟩ := x.authorized; ⟨a⟩, fun ⟨a⟩ => ⟨a.installation f⟩⟩

/-- Applies to the authorization field of the actual script step.
No separate operand-typing or semantic agreement hypotheses. -/
theorem ready {ts ms rs} (on : w.rules = some r) (own : Adapter.OwnsRelations r)
    (src : d.val = .relations ts ms rs) (h : Authorized w v s d p) :
    ∃ x : Whole.Installation contract f s d p, law x :=
  (aligned_iff f on).mpr (Proofs.justified on own src h)

/-- Recover an aligned step for a selected group in any import, together
with its job in the schedule and the extension into the final world. -/
theorem source_ready (own : Adapter.OwnsRelations r) {D inputs path ts ms rs}
    (b : Elaboration.DevelopmentWith r D inputs)
    (src : Elaboration.InSources inputs path (.relations ts ms rs)) (on : Elaboration.selected r.target ts) :
    ∃ s span p, let d : Surface.Decl := ⟨span, .relations ts ms rs⟩
      s.path = path ∧ Elaboration.Job.install s d p ∈ b.files.jobs ∧
      ∃ (w : World) (job : Elaboration.CheckedInstallation w s d p) (_ : Extension job.world b.world)
        (x : Whole.Installation contract job.extension s d p), law x :=
  Proofs.source_ready own b src on

/-- One rule fires exactly when its whole premise evaluates to true in
the candidate and its written arguments give the requested tuple. -/
theorem immediate {E ms rs} {b : Linked E w s ms rs} (z : Syntax.Reading b)
    {T : TypeModel} (M : Model w.frag) (δ : TyEnv b.ps.length)
    (h : Syntax.Meaning (context E w s ms b.ps b.sig) δ) (X : Fact T b.sig δ → Bool) (x : Fact T b.sig δ) :
    Silmaril.Semantics.SOS.immediate (Syntax.ground M δ h z.clauses) (fun y => X y = true) x ↔
      ∃ k ρ, (z.clauses k).premise.tree.denote M δ (Syntax.interpret δ h X) ρ = true ∧
        (z.clauses k).head.fact M δ h ρ = x :=
  Proofs.immediate z M δ h X x

/-- The installation callback is independent of the expression reader
used for ordinary definitions and claims. Other install kinds decline. -/
def install? (own : Adapter.OwnsRelations r) (on : w.rules = some r) (i : Elaboration.CheckedInstallation w s d p) :
    Option (PLift (∃ x : Whole.Installation contract i.extension s d p, law x)) :=
  match d, i with
  | ⟨_, .relations ..⟩, i => some ⟨ready i.extension on own rfl i.justified⟩
  | _, _ => none

def profile : Whole.Profile := { Whole.Profile.ordinary with install := contract }

def alignment : Whole.Alignment profile :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, law⟩

def reader (own : Adapter.OwnsRelations r) : Whole.Reader alignment (some r) where
  expression := (Whole.Reader.ordinary (some r)).expression
  install := install? own

namespace Evidence
variable (a : Evidence w v s d p) (later : Extension v u)

include a in
theorem populated : 0 < (Whole.operands d.val).length := Proofs.populated a

/-- Each position has one context with the group's rigid type parameters.
A single context still admits every assignment of those type parameters. -/
theorem single (i) :
    a.plan i = .single (clauseTrees a.reading (locate a.group.original i)).1 := by
  have move {x y : Frame} (eq : x = y) (cs : ClauseTrees x s.visible a.group.rules) k :
      ((eq ▸ cs : ClauseTrees y s.visible a.group.rules) k).1 = (cs k).1 := by cases eq; rfl
  exact congrArg Whole.Family.single (move a.same.symm _ _)

/-- The casts in the plan only change the indices. The chosen tree
is the premise or argument of the selected clause. -/
theorem operand (i) (ν : (a.plan i).Index) :
    HEq ((a.installation f).trees i ν) (clauseTrees a.reading (locate a.group.original i)).2 := by
  have move {x y : Frame} (eq : x = y) (cs : ClauseTrees x s.visible a.group.rules) k :
      HEq ((eq ▸ cs : ClauseTrees y s.visible a.group.rules) k).2 (cs k).2 := by cases eq; rfl
  exact (a.clauses.operand a.group.original i ν).trans (move a.same.symm _ _)

theorem earlier : Hom.left.comp (a.embed f) = (transport a.same.symm).comp f.hom := rfl

/-- One total interpretation of the old globals and every new predicate,
constructor, checker and search mode, even after further imports. -/
theorem reduct :
    @Model.reduct a.prev.types _ _ ((a.embed f).comp later.hom)
        (u.runtimeAt (later.types_eq.trans (congrArg Frame.types a.after))) =
      @Model.sum a.prev.types _ _ a.prev.runtime a.assignment :=
  (congrArg (@Model.reduct a.prev.types _ _ (a.embed f))
    (later.runtimeAt_reduct (congrArg Frame.types a.after))).trans (Proofs.batch a f)

theorem canonical (x : Entry (Adapter.fragment a.group.linked)) :
    u.lookup (s.key (Adapter.spelling a.group.linked x)) =
      some (x.map (Hom.right.comp ((a.embed f).comp later.hom))) :=
  later.lookup (Proofs.names a f x)

/-- The selected group in the later world, with the same clauses as
the contract and the actual symbol map of the installation. -/
def retained : Syntax.Group a.policy u s.path a.group.members a.group.rules where
  before := w
  active := a.enabled
  later := f.comp later
  world := a.prev
  same := a.same
  scope := s
  path_eq := rfl
  linked := a.group.linked
  advertised := a.advertised
  types := later.types_eq.trans (congrArg Frame.types a.after)
  hom := (a.embed f).comp later.hom
  earlier := congrArg (@Model.reduct a.prev.types _ _ Hom.left) (a.reduct f later)
  model := (congrArg (fun M => Adapter.Interprets a.group.linked
    (@Model.reduct a.prev.types _ _ Hom.right M)) (a.reduct f later)).mpr a.meaning
  lookup := a.canonical f later

/-- The rules in this equivalence use precisely the reading selected
for the aligned operands. -/
theorem accepts_iff (δ : TyEnv a.group.linked.ps.length) (i : Fin a.group.members.length)
    (xs : Args a.prev.types a.group.linked.sig δ i) :
    letI := a.prev.types
    (a.retained f later).accepts δ i xs = true ↔ Silmaril.Semantics.SOS.Derives
      (Syntax.ground a.prev.runtime δ (Expression.Installed.interpret a.prev.runtime δ) a.reading.clauses) ⟨i, xs⟩ := by
  let g := a.retained f later
  exact (g.accepts_iff δ i xs).trans (((Syntax.read g.linked).derives_iff (g.laws δ) i xs).trans
    (a.reading.derives_iff (g.laws δ) i xs).symm)

/-- The installed assignment satisfies the equations on the very
trees used by the plan. Leastness follows from finite derivability. -/
theorem unfolds (δ : TyEnv a.group.linked.ps.length) (x : Fact a.prev.types a.group.linked.sig δ) :
    letI := a.prev.types
    let X := fun y : Fact a.prev.types a.group.linked.sig δ => (a.retained f later).accepts δ y.1 y.2
    let h : Syntax.Meaning (context (Adapter.environment s) a.prev s a.group.members
      a.group.linked.ps a.group.linked.sig) δ := Expression.Installed.interpret a.prev.runtime δ
    X x = true ↔ ∃ k ρ,
      (a.reading.clauses k).premise.tree.denote a.prev.runtime δ (Syntax.interpret δ h X) ρ = true ∧
      (a.reading.clauses k).head.fact a.prev.runtime δ h ρ = x := by
  dsimp only; rw [← immediate]
  simp_rw [accepts_iff]
  rw [Silmaril.Semantics.SOS.immediate_derives]

end Evidence
end Silmaril.Logic.Lem.Indreln.Source.Coverage
