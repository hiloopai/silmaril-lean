module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Install
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Thms
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Every written operand, at every admitted size, of an installed relation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core Reconstruction Development
open Elaboration (Frame World Rules Extension CheckedInstallation)

variable {D : TypeModel} {L : Dialect D} {t : Surface.Target}
  {w v : World} {s d p} {e : Extension w v}

namespace Evidence
variable {before after : Frame} (a : Evidence L t before after s d p)

def symbols : Hom a.batch.header.fragment after.frag :=
  congrArg Frame.frag a.output ▸ (Hom.right : Hom _ (a.prev.frag.sum a.batch.header.fragment))

theorem found (i : Fin a.batch.ms.length) :
    after.familyAt (a.batch.key i) = some ((a.batch.header.family i).map a.symbols) := by
  obtain ⟨u, _, _, b, rfl⟩ := a
  exact b.installed i

theorem assigned :
    (Interpretation.mk after.types after.runtime).reduct a.symbols = ⟨a.prev.types, a.batch.table⟩ := by
  obtain ⟨u, _, _, b, rfl⟩ := a
  exact congrArg (Interpretation.mk u.types) b.package.correct

def trees (ν : a.batch.header.Index) : Coverage.ClauseTrees before s.visible a.batch.rs :=
  cast (congrArg (fun f => Coverage.ClauseTrees f s.visible a.batch.rs) a.same) (a.batch.family.group ν).trees

theorem operand (ν : a.batch.header.Index) (j : Coverage.Slot a.batch.rs) :
    (a.trees ν j).1 = ((a.batch.family.group ν).trees j).1 ∧
      HEq (a.trees ν j).2 ((a.batch.family.group ν).trees j).2 := by
  obtain ⟨_, _, rfl, _, _⟩ := a
  exact ⟨rfl, HEq.rfl⟩

/-- The row/column bijection is shared with the finite and unsized
readers. Each occurrence ranges over the complete header domain. -/
def plan : Whole.Plan d := fun i =>
  ⟨a.batch.header.Index, a.batch.family.populated, fun ν => (a.trees ν (Coverage.locate a.batch.original i)).1⟩

end Evidence

def contract (L : Dialect D) (t : Surface.Target) : Whole.Contract :=
  fun {w v} _ s d p plan => ∃ a : Evidence L t w.frame v.frame s d p, plan = a.plan

variable (a : Evidence L t w.frame v.frame s d p)

def Evidence.installation (e : Extension w v) : Whole.Installation (contract L t) e s d p :=
  ⟨a.plan, ⟨a, rfl⟩, fun i ν => (a.trees ν).trees a.batch.original i ()⟩

theorem Evidence.tree_at (i : Fin (Whole.operands d.val).length) (ν : a.batch.header.Index) :
    let u := (a.batch.family.group ν).trees (Coverage.locate a.batch.original i)
    ((a.installation e).plan i).context ν = u.1 ∧ HEq ((a.installation e).trees i ν) u.2 := by
  obtain ⟨ctx, tree⟩ := a.operand ν (Coverage.locate a.batch.original i)
  exact ⟨ctx, ((a.trees ν).operand a.batch.original i ()).trans tree⟩

theorem Evidence.canonical {z : World} (tail : Extension v z) (i : Fin a.batch.ms.length) :
    z.familyAt (a.batch.key i) = some ((a.batch.header.family i).map (a.symbols.comp tail.hom)) :=
  tail.family (a.found i)

/-- The same inclusion that preserves lookup preserves the entire
predicate table, at every size and type assignment. -/
theorem Evidence.preserved {z : World} (tail : Extension v z) :
    (runtime z).reduct (a.symbols.comp tail.hom) = ⟨a.prev.types, a.batch.table⟩ :=
  (congrArg (Interpretation.reduct a.symbols) (runtime_reduct tail)).trans a.assigned

/-- The whole history uses the pinned preceding interpretation. To
vary it, re-establish realization and monotonicity for the new model. -/
def meaning (L : Dialect D) (t : Surface.Target) : Standard.Denotation.Whole.Meaning (contract L t) :=
  fun {w v e s d p} x N =>
    (∃ a : Evidence L t w.frame v.frame s d p, x = a.installation e) ∧
    N.reduct e.hom = runtime w ∧
    ∀ a : Evidence L t w.frame v.frame s d p, x = a.installation e →
      N.reduct a.symbols = ⟨a.prev.types, a.batch.table⟩ ∧ a.batch.Specifies a.batch.table

def alignment (L : Dialect D) (t : Surface.Target) :
    Whole.Alignment {Whole.Profile.ordinary with install := contract L t} :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, Standard.Denotation.Whole.inputLaw pinned (meaning L t)⟩

theorem Evidence.input (batch : installs e = true) : (alignment L t).install (a.installation e) :=
  (Standard.Denotation.Whole.pinned_input_iff _ batch).mpr
    ⟨⟨a, rfl⟩, runtime_reduct e, fun b _ => ⟨b.assigned, b.batch.specifies b.enabled⟩⟩

theorem Batch.issued {r : Rules} (b : Batch L t w s d p) (inc : (policy L t).Included r)
    (on : w.rules = some r) :
    ∃ x : Whole.Installation _ (b.install inc on).extension s d p, (alignment L t).install x := by
  let a : Evidence L t w.frame (b.install inc on).world.frame s d p := ⟨w, by simp [on], rfl, b, rfl⟩
  exact ⟨_, a.input rfl⟩

/-- Other relation policies may coexist if they cannot issue a
family publication for a relations declaration. -/
def Owns (L : Dialect D) (r : Rules) : Prop :=
  ∀ w s span ts ms rs p v, let d : Surface.Decl := ⟨span, .relations ts ms rs⟩
    p.families ≠ [] → (r.declaration w s d p v ∨ ∃ cs, r.declarationStep w s d p v cs) →
      Nonempty (Evidence L r.target w v s d p)

theorem owns : Owns L (policy L t) :=
  fun _ _ _ _ _ _ _ _ _ h => h.resolve_right fun ⟨_, nope⟩ => nope

theorem ready {r span ts ms rs} (own : Owns L r) (on : w.rules = some r)
    (i : CheckedInstallation w s ⟨span, .relations ts ms rs⟩ p)
    (mark : p.families ≠ []) (batch : installs i.extension = true) :
    ∃ x : Whole.Installation _ i.extension s ⟨span, .relations ts ms rs⟩ p, (alignment L r.target).install x := by
  obtain ⟨q, eq, h⟩ := i.justified; cases Option.some.inj (eq.symm.trans on)
  obtain ⟨a⟩ := own _ _ _ _ _ _ _ _ mark (h.imp_right fun ⟨cs, h, _⟩ => ⟨cs, h⟩)
  exact ⟨_, a.input batch⟩

def reader {r} (own : Owns L r) : Whole.Reader (alignment L r.target) (some r) where
  expression := (Whole.Reader.ordinary (some r)).expression
  install {_ _ d p} on job :=
    match d, job with
    | ⟨_, .relations ..⟩, i =>
      if h : p.families ≠ [] ∧ installs i.extension then some ⟨ready own on i h.1 h.2⟩ else none
    | _, _ => none

end Silmaril.Logic.Lem.Indreln.Source.Sized
