module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Written.Contract
public import Silmaril.Logic.Lem.Development.Source.Thms

/-! # Whole-source readings and preservation under later imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Core Reconstruction
open Elaboration (World Component Extension)
open Source.Written (decl)

variable {t : Surface.Target} {r : Elaboration.Rules} {D T : TypeModel} {k : Nat} {qualified : Bool} {h : Header k qualified}
    {w : World} {s : Elaboration.Scope} (inc : Component (Numeric.Class.rules t) r D)
    (on : w.rules = some r) {a : Format h w} (o : Origin h w (inc.readNotes on) s a) (q : Program o T)

/-- The same canonical families and simultaneous solution survive
any suffix. This refers to the actual lexical prefix, including its
class inventory, even if later declarations shadow a name. -/
theorem linked {z : World} (tail : Extension (o.after inc q on) z) :
    (∀ i, z.familyAt (o.key i) = some ((h.family i).map (Hom.right.comp tail.hom))) ∧
    (Development.runtime z).reduct (Hom.right.comp tail.hom) = ⟨w.types, (o.primitives q).reference⟩ :=
  ⟨fun i => tail.family (o.found inc q on i),
   congrArg (Interpretation.reduct Hom.right) (Development.runtime_reduct tail)⟩

/-- Use one pair of induced target interpretations for the expressions
transported to the final signature. -/
theorem linked_targets {z : World} (tail : Extension (o.after inc q on) z) :
    letI := w.types
    ClosedTargets (fun j => (((o.sides q.vectors j).1.map tail.hom), (o.sides q.vectors j).2.map tail.hom))
      (z.runtimeAt tail.types_eq) := by
  let _ := w.types; apply (closedTargets_iff _ _).mpr; intro j δ
  erw [Term.value, Term.value, Term.eval_map tail.hom, Term.eval_map tail.hom, tail.runtimeAt_reduct rfl]
  exact (closedTargets_iff _ _).mp (o.installed inc q on) j δ

namespace Ordered
variable {P : Pattern.Linker.Profile} {notes : List Numeric.Class.Note} {span : Surface.Span} {ts : Surface.Targets}
    (u : Group h w notes s P)

/-- Keep each occurrence, including interleaved and shadowed rows. -/
def plan : Whole.Plan (decl span ts u.binding) := fun p =>
  let j := Source.Written.position p
  let m := matrix u
  ⟨h.Index, u.populated, fun v => m.operand v (m.layout.owner j) (m.layout.offset j)⟩

noncomputable def trees (hd : w.types = Numeric.Vector.types T) :
    (plan (span := span) (ts := ts) u).Trees w s := fun p v =>
  let m := matrix u
  let j := Source.Written.position p
  have eq := (congrArg Surface.Binding.body (m.layout.original j)).trans (Source.Written.body_at p).symm
  eq ▸ m.tree v (m.layout.owner j) (m.layout.offset j) hd

end Ordered

namespace Written
variable {h : Header k} (o : Origin h w (inc.readNotes on) s) (q : Program o T)
variable {span : Surface.Span} {ts : Surface.Targets}

section
variable {notes : List Numeric.Class.Note} (u : Origin h w notes s) {hd : w.types = Numeric.Vector.types T}
  (ys : Forest u hd)

def slot (i : Fin (Whole.operands (decl span ts (List.ofFn u.binding)).val).length) : Fin k :=
  (Source.Written.position i).cast List.length_ofFn

def plan : Whole.Plan (decl span ts (List.ofFn u.binding)) := fun i => u.context _ (ys (slot u i)).inside

def trees : (plan (span := span) (ts := ts) u ys).Trees w s := fun i v =>
  have eq : (Whole.operands (decl span ts (List.ofFn u.binding)).val).get i = (u.binding (slot u i)).body :=
    (Source.Written.body_at i).trans (congrArg Surface.Binding.body (List.get_ofFn ..))
  eq.symm ▸ (ys (slot u i)).trees v

end

/-- A single forest supplies both the denotation and every saved
operand, indexed in source order. -/
inductive Matches (t : Surface.Target) : {w v : World} → Extension w v → (s : Elaboration.Scope) →
    (d : Surface.Decl) → Elaboration.Publication → (p : Whole.Plan d) → p.Trees w s → Prop where
  | group {w : World} {s r D k T span ts} {h : Header k} (inc : Component (Numeric.Class.rules t) r D)
      (on : w.rules = some r) (o : Origin h w (inc.readNotes on) s) (q : Program o T)
      (sel : Elaboration.selected t ts = true) (ys : Forest o q.types) :
      Matches t (o.extension inc q on) s (decl span ts (List.ofFn o.binding)) h.publication (plan o ys) (trees o ys)
  | ordered {w : World} {s r D k T P span ts qualified} {h : Header k qualified}
      (inc : Component (Numeric.Class.rules t) r D) (on : w.rules = some r)
      (o : Ordered.Group h w (inc.readNotes on) s P) (q : Program o T) (sub : (rules t P).Included r)
      (sel : Elaboration.selected t ts = true) :
      Matches t (o.extension inc q on) s (decl span ts o.binding) h.publication
        (Ordered.plan o) (Ordered.trees o q.types)

def contract (t : Surface.Target) : Whole.Contract := fun f s d p a => ∃ u, Matches t f s d p a u

def law (t : Surface.Target) : Whole.Contract.Law (contract t) :=
  fun {_ _ f s d p} x => Matches t f s d p x.plan x.trees

theorem issued {d : Surface.Decl} (sub : (rules t).Included r)
    (src : d.val = .value (.recursive ts (List.ofFn o.binding))) (sel : Elaboration.selected t ts = true) :
    ∃ x : Whole.Installation (contract t) (o.install inc sub on q src sel).extension s d h.publication, law t x := by
  obtain ⟨_, _⟩ := d; cases src; obtain ⟨ys⟩ := o.reading q.types
  exact ⟨⟨plan o ys, ⟨_, .group inc on o q sel ys⟩, trees o ys⟩, .group inc on o q sel ys⟩

end Written

theorem Ordered.issued {P ts d} (u : Ordered.Group h w (inc.readNotes on) s P) (p : Program u T)
    (sub : (rules t P).Included r) (src : d.val = .value (.recursive ts u.binding))
    (sel : Elaboration.selected t ts = true) :
    ∃ x : Whole.Installation (Written.contract t) (Ordered.install inc sub on u p src sel).extension s d h.publication,
      Written.law t x := by
  obtain ⟨_, _⟩ := d; cases src
  exact ⟨⟨Ordered.plan u, ⟨_, .ordered inc on u p sub sel⟩, Ordered.trees u p.types⟩, .ordered inc on u p sub sel⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
