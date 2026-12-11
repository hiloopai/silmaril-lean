module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Code
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Install
public import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Install

/-! # Proof-supplied publication as ordinary length-qualified families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Core
open Elaboration (World Scope Component Extension)
open Numeric.Class (Note)
variable {t : Surface.Target} {r : Elaboration.Rules} {D T : TypeModel}
    (inc : Component (Numeric.Class.rules t) r D) (v : World) (hr : v.rules = some r)

def record (ns : List Note) : World := {v with notes := ns.map (inc.note hr) ++ v.notes}

def recording : (ns : List Note) → Extension v (record inc v hr ns)
  | [] => .id v
  | n :: ns => (recording ns).comp (.note (record inc v hr ns) (inc.note (w := record inc v hr ns) hr n))

theorem record_notes (ns : List Note) :
    inc.readNotes (w := record inc v hr ns) hr = List.append ns (inc.readNotes hr) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact (inc.read_note (w := record inc v hr ns) hr n).trans (congrArg (n :: ·) ih)

variable {k : Nat} {qualified : Bool} {h : Header k qualified} {w notes s} {a : Format h w}
    (o : Origin h w notes s a)

/-- Formation alone authorizes no batch. Both interpretations need
a solution at each assignment. Native vectors are required at runtime. -/
structure Program (T : TypeModel) where
  types : w.types = Numeric.Vector.types T
  vectors : Hom Numeric.Vector.fragment w.frag
  faithful : @Model.reduct (Numeric.Vector.types T) _ _ vectors (w.runtimeAt types) = Numeric.Vector.model T
  impl : ∀ v, Implementation w (o.bodies vectors v)

namespace Origin
variable (q : Program o T)

def key (_o : Origin h w notes s a) (i : Fin k) := s.key (h.name i)

def primitives : Elaboration.Primitives w where
  frag := h.fragment
  symbolEq := h.symbolEq
  names _ := none
  fresh _ _ eq := nomatch eq
  unique _ _ _ eq := nomatch eq
  families := (List.finRange k).map fun i => (o.key i, h.family i)
  reference := letI := w.types; o.model q.vectors fun v => (q.impl v).runtime
  implementation := letI := w.types; o.model q.vectors fun v => (q.impl v).runtime
  correct := rfl
  abstractModel := fun [_] => o.model q.vectors fun v => (q.impl v).generic

def published : List Note := (List.finRange k).map fun i => .signature (o.key i) (h.spec i)

variable (on : w.rules = some r)

def after : World := record inc (w.install (o.primitives q)) on o.published

def extension : Extension w (o.after inc q on) :=
  (Extension.install w (o.primitives q) (by simp [on])).comp (recording inc (w.install (o.primitives q)) on o.published)

theorem found (i) : (o.after inc q on).familyAt (o.key i) = some ((h.family i).map Hom.right) :=
  World.install_family (o.primitives q) (o.fresh i).2 (Proofs.lookup o.key h.family _ i (o.slot i))

theorem recorded (i) :
    (Numeric.Class.signatures (inc.readNotes (w := o.after inc q on) on)).lookup (o.key i) = some (h.spec i) := by
  unfold after; erw [record_notes]
  exact Proofs.notes o.key h.spec _ i (o.slot i) (inc.readNotes on)

theorem installed : letI := w.types; ClosedTargets (o.sides q.vectors) (o.after inc q on).runtime :=
  letI := w.types
  (o.targets_iff _ _).mpr ((o.solutions_iff _ (fun v => (q.impl v).runtime) _).mpr rfl)

theorem installed_generic {U : TypeModel} :
    ClosedTargets (o.sides q.vectors) (@World.model (o.after inc q on) U) :=
  (o.targets_iff _ _).mpr ((o.solutions_iff _ (fun v => (q.impl v).generic) _).mpr rfl)

variable {h : Header k} (o : Origin h w notes s) (q : Program o T)

/-- No solution or installation is required to test a candidate. -/
theorem runtime_source_iff (hd : w.types = Numeric.Vector.types T)
    (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (w.runtimeAt hd) = Numeric.Vector.model T)
    (on : w.rules.isSome) (ys : Forest o hd) (Y : @Model w.types h.fragment) :
    (letI := Numeric.Vector.types T
     ∀ v δ, Equations o hd ys w.runtime v δ (h.tables (hd ▸ Y) v δ)) ↔ o.solutions V ⟨w.types, w.runtime⟩ Y :=
  Proofs.source o hd V faithful on ys Y

/-- Exact source equations characterize the designated fresh model,
including all assignments invisible in the erased types. -/
theorem source_iff (on : w.rules = some r) (ys : Forest o q.types) (Y : @Model w.types h.fragment) :
    (letI := Numeric.Vector.types T
     ∀ v δ, Equations o q.types ys w.runtime v δ (h.tables (q.types ▸ Y) v δ)) ↔
      Y = (o.primitives q).reference :=
  (o.runtime_source_iff q.types q.vectors q.faithful (by simp [on]) ys Y).trans
    (o.solutions_iff _ (fun v => (q.impl v).runtime) Y)

end Origin

/-- Only a selected declaration with the entire binding list in
source order can install these families. The notes use the same
component that checked the reservations. -/
inductive Declaration (t : Surface.Target) (P : Pattern.Linker.Profile := .standard) :
    Elaboration.Frame → Scope → Surface.Decl → Elaboration.Publication → Elaboration.Frame → Prop where
  | group {r D w s d ts k T} {h : Header k} (cls : Component (Numeric.Class.rules t) r D)
      (on : w.rules = some r) (o : Origin h w (cls.readNotes on) s) (q : Program o T) :
      d.val = .value (.recursive ts (List.ofFn o.binding)) → Elaboration.selected t ts = true →
      Declaration t P w.frame s d h.publication (o.after cls q on).frame
  | ordered {r D w s d ts k T qualified} {h : Header k qualified} (cls : Component (Numeric.Class.rules t) r D)
      (on : w.rules = some r) (o : Ordered.Group h w (cls.readNotes on) s P) (q : Program o T) :
      d.val = .value (.recursive ts o.binding) → Elaboration.selected t ts = true →
      Declaration t P w.frame s d h.publication (o.after cls q on).frame
  | reserve {r D w s d x ascii ty site} (cls : Component (Numeric.Class.rules t) r D) (on : w.rules = some r)
      (q : Numeric.Class.Qualified) :
      d.val = .spec x ascii ty → Numeric.Class.Qualified.requested ty = false →
      Ordered.Specifies q s.visible (Numeric.Class.Qualified.lookup (w := w) s.visible (cls.readNotes on) site) ty →
      Declaration t P w.frame s d (q.pending x.val ascii) (w.prepend (cls.note on (.pending (s.key x.val) q))).frame

def rules (t : Surface.Target) (P : Pattern.Linker.Profile := .standard) : Elaboration.Rules where
  target := t
  basis := (Clauses.rules t P).basis
  declaration := Declaration t P

def Origin.install {h : Header k} (sub : (rules t).Included r) (on : w.rules = some r)
    (o : Origin h w (inc.readNotes on) s) (q : Program o T) {d : Surface.Decl} {ts}
    (src : d.val = .value (.recursive ts (List.ofFn o.binding))) (sel : Elaboration.selected t ts = true) :
    Elaboration.Installation w s d h.publication :=
  ⟨_, o.extension inc q on, r, on, sub.2.2.1 _ _ _ _ _ (.group inc on o q src sel)⟩

def Ordered.install {P} (sub : (rules t P).Included r) (on : w.rules = some r)
    (o : Ordered.Group h w (inc.readNotes on) s P) (q : Program o T) {d : Surface.Decl} {ts}
    (src : d.val = .value (.recursive ts o.binding)) (sel : Elaboration.selected t ts = true) :
    Elaboration.Installation w s d h.publication :=
  ⟨_, o.extension inc q on, r, on, sub.2.2.1 _ _ _ _ _ (.ordered inc on o q src sel)⟩

/-- Opt in at the original val for predicates on types only or an empty
prefix. Reserve the same family slot and ordered inputs as a mixed val. -/
def Ordered.reserve {P} (sub : (rules t P).Included r) (on : w.rules = some r)
    (q : Numeric.Class.Qualified) {d : Surface.Decl} {x ascii ty site}
    (src : d.val = .spec x ascii ty) (other : Numeric.Class.Qualified.requested ty = false)
    (sig : Ordered.Specifies q s.visible (Numeric.Class.Qualified.lookup (w := w) s.visible (inc.readNotes on) site) ty) :
    Elaboration.Installation w s d (q.pending x.val ascii) :=
  ⟨_, .note w (inc.note on (.pending (s.key x.val) q)), r, on, sub.2.2.1 _ _ _ _ _ (.reserve inc on q src other sig)⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
