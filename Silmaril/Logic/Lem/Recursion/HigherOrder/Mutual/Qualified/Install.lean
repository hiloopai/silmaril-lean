module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Meaning
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Notes

/-! # Publishing permuted members and their qualified source schemes together -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
open Core
open Elaboration (World Scope Component Extension)
open Classes.Adapter (Note inventory)

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}
    (inc : Component (Classes.Adapter.rules t) r D) (v : World) (hr : v.rules = some r)

def record (ns : List Note) : World :=
  {v with notes := ns.map (inc.note hr) ++ v.notes}

def recording : (ns : List Note) → Extension v (record inc v hr ns)
  | [] => .id v
  | n :: ns => (recording ns).comp (.note (record inc v hr ns) (inc.note (w := record inc v hr ns) hr n))

theorem record_notes (ns : List Note) :
    inc.readNotes (w := record inc v hr ns) hr = List.append ns (inc.readNotes hr) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact (inc.read_note (w := record inc v hr ns) hr n).trans (congrArg (n :: ·) ih)

theorem recorded_exposes {s : Scope} {xs : List String} {ns : List Note}
    (spec : Fin xs.length → Classes.Qualified) (i : Fin xs.length)
    (slot : Recursion.Source.index s xs (s.key (xs.get i)) = some i)
    (hm : ((inventory ns s.visible).context.methods.lookup (s.key (xs.get i))).isNone)
    (ha : ((inventory ns s.visible).context.replacements.lookup (s.key (xs.get i))).isNone)
    (v : World) (c : v.frag.Const (spec i).lower)
    (hc : v.lookup (s.key (xs.get i)) = some ⟨_, c⟩) :
    let notes := List.ofFn fun j => Note.definition (s.key (xs.get j)) (spec j)
    Classes.Adapter.Exposes v (inventory (notes ++ ns) s.visible).context (s.key (xs.get i)) ⟨_, .qualified (spec i) c⟩ :=
  Proofs.exposes spec i slot hm ha v c hc

namespace Origin
variable {w s info ps xs S p a} (o : Origin w s info ps xs S p a) (q : Implementation w o.bodies)

def slots : Slots w xs.length := ⟨fun i => s.key (xs.get i), o.slot, o.fresh⟩

def primitives : Elaboration.Primitives w :=
  letI := w.types
  o.slots.batch a.publicSig (a.toPublic (Solution.model q.runtime)) (fun [_] => a.toPublic (Solution.model q.generic))

def notes (_o : Origin w s info ps xs S p a) : List Note :=
  List.ofFn fun i => .definition (s.key (xs.get i)) (a.spec i)

variable (on : w.rules = some r)

def after : World := record inc (w.install (o.primitives q)) on o.notes

def extension : Extension w (o.after inc q on) :=
  (Extension.install w (o.primitives q) (by simp [on])).comp (recording inc (w.install (o.primitives q)) on o.notes)

theorem recorded : inc.readNotes (w := o.after inc q on) on = List.append o.notes (inc.readNotes on) :=
  record_notes inc (w.install (o.primitives q)) on o.notes

theorem lookup (i) : (o.after inc q on).lookup (s.key (xs.get i)) = some ⟨(a.spec i).lower, .inr (.fn i)⟩ :=
  o.slots.batch_lookup a.publicSig _ _ i

theorem installed :
    letI := w.types; ClosedTargets (a.sides o.bodies) (o.after inc q on).runtime :=
  letI := w.types
  a.realizes q.runtime

theorem installed_generic {T : TypeModel} :
    ClosedTargets (a.sides o.bodies) (@World.model (o.after inc q on) T) :=
  a.realizes (@Implementation.generic _ _ _ _ _ q T)

end Origin

/-- The class inventory exposes the new Core symbol at its original
qualified scheme. -/
theorem Origin.exposes {w s ps xs S p a} (on : w.rules = some r)
    (o : Origin w s (inventory (inc.readNotes on) s.visible) ps xs S p a) (q : Implementation w o.bodies)
    (i : Fin xs.length) :
    let v := o.after inc q on
    Classes.Adapter.Exposes v (inventory (inc.readNotes (w := v) on) s.visible).context (s.key (xs.get i))
      ⟨_, .qualified (a.spec i) (.inr (.fn i))⟩ := by
  dsimp only
  rw [o.recorded]
  exact recorded_exposes a.spec i (o.slot i) (o.signed i).2.2.2.2.1 (o.signed i).2.2.2.2.2 _ _ (o.lookup inc q on i)

/-- A signed group can discharge only these pending keys. Both the
preceding inventory and the new notes use the same component. -/
inductive Declaration (target : Surface.Target) :
    Elaboration.Frame → Scope → Surface.Decl → Elaboration.Publication → Elaboration.Frame → Prop where
  | group {r D w s d ts ps xs S p a} (cls : Component (Classes.Adapter.rules target) r D)
      (on : w.rules = some r)
      (o : Origin w s (inventory (cls.readNotes on) s.visible) ps xs S p a) (q : Implementation w o.bodies) :
      d.val = .value (.recursive ts (List.ofFn o.binding)) → Elaboration.selected target ts = true →
      Declaration target w.frame s d {values := xs} (o.after cls q on).frame

def rules (t : Surface.Target) : Elaboration.Rules := { target := t, declaration := Declaration t }

def Origin.install {w s ps xs S p a} (sub : (rules t).Included r) (on : w.rules = some r)
    (o : Origin w s (inventory (inc.readNotes on) s.visible) ps xs S p a) (q : Implementation w o.bodies)
    {d : Surface.Decl} {ts} (shape : d.val = .value (.recursive ts (List.ofFn o.binding)))
    (sel : Elaboration.selected t ts = true) : Elaboration.Installation w s d {values := xs} :=
  ⟨_, o.extension inc q on, r, on, sub.2.2.1 _ _ _ _ _ (.group inc on o q shape sel)⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
