module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Standard
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Qualified.Inversion

/-! # Exact operands and conserved dictionary-taking predicates after linking -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified
open Core Reconstruction Development
open Elaboration (Frame World Extension CheckedInstallation)
variable {t : Surface.Target} {p : Standard.Prepared t} {w v : World} {s d pub} {e : Extension w v}

namespace Evidence
variable {u z : Frame} (a : Evidence p u z s d pub)

def symbols : Hom a.batch.header.fragment z.frag :=
  congrArg Frame.frag a.output ▸ (Hom.right : Hom _ (a.prev.frag.sum a.batch.header.fragment))

theorem found (i : Fin a.batch.ms.length) :
    z.familyAt (a.batch.key i) = some ((a.batch.header.family i).map a.symbols) := by
  obtain ⟨_, _, _, on, inc, _, b, rfl⟩ := a
  exact b.found ((Numeric.Class.part p).trans inc) on i

theorem assigned :
    (Interpretation.mk z.types z.runtime).reduct a.symbols = ⟨a.prev.types, a.batch.package.reference⟩ := by
  obtain ⟨f, _, _, _, _, _, b, rfl⟩ := a
  exact congrArg (Interpretation.mk f.types) b.package.correct

def trees (ν : a.batch.header.Index) : Coverage.ClauseTrees u s.visible a.batch.rs :=
  cast (congrArg (fun f => Coverage.ClauseTrees f s.visible a.batch.rs) a.same) (a.batch.family.group ν).trees

theorem operand (ν : a.batch.header.Index) (j : Coverage.Slot a.batch.rs) :
    (a.trees ν j).1 = ((a.batch.family.group ν).trees j).1 ∧
      HEq (a.trees ν j).2 ((a.batch.family.group ν).trees j).2 := by
  obtain ⟨_, rfl, _⟩ := a
  exact ⟨rfl, HEq.rfl⟩

def plan : Whole.Plan d := fun i =>
  ⟨a.batch.header.Index, a.batch.family.populated, fun ν => (a.trees ν (Coverage.locate a.batch.original i)).1⟩

end Evidence

def contract (p : Standard.Prepared t) : Whole.Contract :=
  fun {w v} _ s d pub plan => ∃ a : Evidence p w.frame v.frame s d pub, plan = a.plan

variable (a : Evidence p w.frame v.frame s d pub)

def Evidence.installation (e : Extension w v) : Whole.Installation (contract p) e s d pub :=
  ⟨a.plan, ⟨a, rfl⟩, fun i ν => (a.trees ν).trees a.batch.original i ()⟩

theorem Evidence.tree_at (i : Fin (Whole.operands d.val).length) (ν : a.batch.header.Index) :
    let u := (a.batch.family.group ν).trees (Coverage.locate a.batch.original i)
    ((a.installation e).plan i).context ν = u.1 ∧ HEq ((a.installation e).trees i ν) u.2 := by
  obtain ⟨ctx, tree⟩ := a.operand ν (Coverage.locate a.batch.original i)
  exact ⟨ctx, ((a.trees ν).operand a.batch.original i ()).trans tree⟩

theorem Evidence.linked {z : World} (tail : Extension v z) :
    (∀ i, z.familyAt (a.batch.key i) = some ((a.batch.header.family i).map (a.symbols.comp tail.hom))) ∧
      (runtime z).reduct (a.symbols.comp tail.hom) = ⟨a.prev.types, a.batch.package.reference⟩ :=
  ⟨fun i => tail.family (a.found i), (congrArg (Interpretation.reduct a.symbols) (runtime_reduct tail)).trans a.assigned⟩

def meaning (p : Standard.Prepared t) : Standard.Denotation.Whole.Meaning (contract p) :=
  fun {w v e s d pub} x N =>
    (∃ a : Evidence p w.frame v.frame s d pub, x = a.installation e) ∧
    N.reduct e.hom = runtime w ∧
    ∀ a : Evidence p w.frame v.frame s d pub, x = a.installation e →
      N.reduct a.symbols = ⟨a.prev.types, a.batch.package.reference⟩ ∧
        a.batch.family.Specifies a.prev.runtime a.batch.package.reference

def alignment (p : Standard.Prepared t) : Whole.Alignment {Whole.Profile.ordinary with install := contract p} :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, Standard.Denotation.Whole.inputLaw pinned (meaning p)⟩

theorem Evidence.input (batch : installs e = true) : (alignment p).install (a.installation e) :=
  (Standard.Denotation.Whole.pinned_input_iff _ batch).mpr
    ⟨⟨a, rfl⟩, runtime_reduct e, fun b _ => ⟨b.assigned, b.batch.specifies (by simp [b.on])⟩⟩

/-- In any admitted final model with pinned installations, read the
whole table through the actual suffix of this job. -/
theorem site_admitted {r D fs} {b : Elaboration.DevelopmentWith r D fs}
    (j : CrossTarget.Scheduled.Site b.world) (mem : j ∈ CrossTarget.Scheduled.sites b.files)
    (a : Evidence p j.before.frame j.after.frame j.scope j.decl j.pub)
    (batch : installs j.install.extension = true) (B) (N : (linked b pinned B).Model) :
    N.val.reduct (a.symbols.comp j.suffix.hom) = ⟨a.prev.types, a.batch.package.reference⟩ ∧
      a.batch.family.Specifies a.prev.runtime a.batch.package.reference :=
  (Standard.Denotation.Whole.site_admitted j mem _ (a.input batch) B N).2.2 a rfl

theorem ready {span ts ms rs} (on : w.rules = some (rules p))
    (i : CheckedInstallation w s ⟨span, .relations ts ms rs⟩ pub)
    (marked : pub.families ≠ []) (batch : installs i.extension = true) :
    ∃ x : Whole.Installation _ i.extension s ⟨span, .relations ts ms rs⟩ pub, (alignment p).install x := by
  obtain ⟨q, eq, h⟩ := i.justified; cases Option.some.inj (eq.symm.trans on)
  obtain ⟨a⟩ := Proofs.owner p marked (h.imp_right fun ⟨cs, h, _⟩ => ⟨cs, h⟩)
  exact ⟨_, a.input batch⟩

def reader (p : Standard.Prepared t) : Whole.Reader (alignment p) (some (rules p)) where
  expression := (Whole.Reader.ordinary (some (rules p))).expression
  install {_ _ d pub} on job :=
    match d, job with
    | ⟨_, .relations ..⟩, i =>
      if h : pub.families ≠ [] ∧ installs i.extension then some ⟨ready on i h.1 h.2⟩ else none
    | _, _ => none

end Silmaril.Logic.Lem.Indreln.Source.Qualified
