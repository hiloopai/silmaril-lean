module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Install
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Read the issued operands and preserve their least model through imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive
open Core Reconstruction Development
open Elaboration (Frame World Rules Extension CheckedInstallation)
open Standard.Denotation.Whole (inputLaw)

variable {T : TypeModel} {L : Dialect T} {t : Surface.Target}
  {w v : World} {s d p} {e : Extension w v}

namespace Evidence
variable {before after : Frame} (a : Evidence L t before after s d p)

def symbols : Hom (declarations a.batch.sig) after.frag :=
  congrArg Frame.frag a.output ▸ (Hom.right : Hom _ (a.prev.frag.sum (declarations a.batch.sig)))

theorem found (i : Fin a.batch.ms.length) :
    after.lookup (a.batch.key i) = some ((a.batch.symbol i).map a.symbols) := by
  obtain ⟨u, _, _, b, rfl⟩ := a
  exact b.installed i

theorem assigned :
    (Interpretation.mk after.types after.runtime).reduct a.symbols = ⟨a.prev.types, a.batch.table⟩ := by
  obtain ⟨u, _, _, b, rfl⟩ := a
  exact congrArg (Interpretation.mk u.types) b.package.correct

def trees : Coverage.ClauseTrees before s.visible a.batch.rs :=
  cast (congrArg (fun f => Coverage.ClauseTrees f s.visible a.batch.rs) a.same) a.batch.group.trees

theorem operand (j : Coverage.Slot a.batch.rs) :
    (a.trees j).1 = (a.batch.group.trees j).1 ∧ HEq (a.trees j).2 (a.batch.group.trees j).2 := by
  obtain ⟨_, _, rfl, _, _⟩ := a
  exact ⟨rfl, HEq.rfl⟩

end Evidence

variable (a : Evidence L t w.frame v.frame s d p)

def contract (L : Dialect T) (t : Surface.Target) : Whole.Contract :=
  fun {w v} _ s d p plan => ∃ a : Evidence L t w.frame v.frame s d p, plan = a.trees.plan a.batch.original

def Evidence.installation (e : Extension w v) : Whole.Installation (contract L t) e s d p :=
  ⟨a.trees.plan a.batch.original, ⟨a, rfl⟩, a.trees.trees a.batch.original⟩

theorem Evidence.tree_at (i : Fin (Whole.operands d.val).length) :
    let u := a.batch.group.trees (Coverage.locate a.batch.original i)
    (a.installation e).plan i = .single u.1 ∧ HEq ((a.installation e).trees i ()) u.2 := by
  obtain ⟨ctx, tree⟩ := a.operand (Coverage.locate a.batch.original i)
  exact ⟨congrArg Whole.Family.single ctx, (a.trees.operand a.batch.original i ()).trans tree⟩

theorem Evidence.canonical {z : World} (tail : Extension v z) (i : Fin a.batch.ms.length) :
    z.lookup (a.batch.key i) = some ((a.batch.symbol i).map (a.symbols.comp tail.hom)) :=
  tail.lookup (a.found i)

/-- A pinned job preserves the earlier model and the unique predicate
table satisfying the source characterization. No claim about arbitrary
reinterpretations of earlier operations is implicit in pinning. -/
def meaning (L : Dialect T) (t : Surface.Target) : Standard.Denotation.Whole.Meaning (contract L t) :=
  fun {w v e s d p} x N =>
    (∃ a : Evidence L t w.frame v.frame s d p, x = a.installation e) ∧
    N.reduct e.hom = runtime w ∧
    ∀ a : Evidence L t w.frame v.frame s d p, x = a.installation e →
      N.reduct a.symbols = ⟨a.prev.types, a.batch.table⟩ ∧ a.batch.Specifies a.batch.table

def alignment (L : Dialect T) (t : Surface.Target) :
    Whole.Alignment {Whole.Profile.ordinary with install := contract L t} :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, inputLaw pinned (meaning L t)⟩

theorem Evidence.input (batch : installs e = true) :
    (alignment L t).install (a.installation e) :=
  (Standard.Denotation.Whole.pinned_input_iff _ batch).mpr
    ⟨⟨a, rfl⟩, runtime_reduct e, fun b _ => ⟨b.assigned, b.batch.specifies b.enabled⟩⟩

/-- For mixed policies, a local certificate suffices. -/
theorem Batch.issued {r : Rules} (b : Batch L t w s d p) (inc : (policy L t).Included r)
    (on : w.rules = some r) :
    ∃ x : Whole.Installation _ (b.install inc on).extension s d p, (alignment L t).install x := by
  let a : Evidence L t w.frame (b.install inc on).world.frame s d p := ⟨w, by simp [on], rfl, b, rfl⟩
  exact ⟨_, a.input rfl⟩

/-- A policy can authorize other declarations independently. -/
def Owns (L : Dialect T) (r : Rules) : Prop :=
  ∀ w s span ts ms rs p v, let d : Surface.Decl := ⟨span, .relations ts ms rs⟩
    (r.declaration w s d p v ∨ ∃ cs, r.declarationStep w s d p v cs) →
      Nonempty (Evidence L r.target w v s d p)

theorem owns : Owns L (policy L t) :=
  fun _ _ _ _ _ _ _ _ h => h.resolve_right fun ⟨_, nope⟩ => nope

theorem ready {r span ts ms rs} (own : Owns L r) (on : w.rules = some r)
    (i : CheckedInstallation w s ⟨span, .relations ts ms rs⟩ p) (batch : installs i.extension = true) :
    ∃ x : Whole.Installation _ i.extension s ⟨span, .relations ts ms rs⟩ p, (alignment L r.target).install x := by
  obtain ⟨q, eq, h⟩ := i.justified; cases Option.some.inj (eq.symm.trans on)
  obtain ⟨a⟩ := own _ _ _ _ _ _ _ _ (h.imp_right fun ⟨cs, h, _⟩ => ⟨cs, h⟩)
  exact ⟨_, a.input batch⟩

def reader {r} (own : Owns L r) : Whole.Reader (alignment L r.target) (some r) where
  expression := (Whole.Reader.ordinary (some r)).expression
  install {_ _ d _} on job :=
    match d, job with
    | ⟨_, .relations ..⟩, i => if h : installs i.extension then some ⟨ready own on i h⟩ else none
    | _, _ => none

theorem site_admitted {r D fs} {b : Elaboration.DevelopmentWith r D fs}
    (z : CrossTarget.Scheduled.Site b.world) (mem : z ∈ CrossTarget.Scheduled.sites b.files)
    (x : Whole.Installation _ z.install.extension z.scope z.decl z.pub) (h : (alignment L r.target).install x) :
    ∀ B (N : (linked b pinned B).Model), meaning L r.target x (N.val.reduct z.suffix.hom) :=
  Standard.Denotation.Whole.site_admitted z mem x h

end Silmaril.Logic.Lem.Indreln.Source.Positive
