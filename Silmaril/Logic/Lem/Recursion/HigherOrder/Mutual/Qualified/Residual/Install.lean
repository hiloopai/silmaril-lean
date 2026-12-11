module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Meaning

/-! # Install qualified exports while keeping the shared workers private -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
open Core
open Elaboration (World Scope Component Extension)
open Classes.Adapter (Note inventory)

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}
    (inc : Component (Classes.Adapter.rules t) r D)

variable {w : World} {s : Scope} {info : Classes.Adapter.Inventory} {ps xs : List String}
    {S : Signature ps.length xs.length} {live : Needs ps.length} {pub : Fin xs.length → Prefix ps.length}
    {e : Layout ps S pub}

/-- The table proof concerns the public wrappers after specialization.
The recursive equations are proved separately at the private signature. -/
structure Exported (o : Origin w s info ps xs S live pub e) {T : TypeModel} (W : Model (worker S live).fragment) where
  model : Model e.lowered.fragment
  agrees : Family.table e.lowered.instances model = (exports S pub).table (publish S live pub o.cover W)

structure Program (o : Origin w s info ps xs S live pub e) where
  impl : Implementation w o.bodies
  runtime : letI := w.types; Exported o (Solution.model impl.runtime)
  generic : [TypeModel] → Exported o (Solution.model impl.generic)

/-- Uniform type parameters need no further coherence hypothesis. -/
def Exported.uniform (o : Origin w s info ps xs S live pub) {T : TypeModel} (W : Model (worker S live).fragment) :
    Exported o W where
  model := fun _ c => c.property ▸ publish S live pub o.cover W _ (.fn c.val)
  agrees := by
    funext δ ⟨i, x⟩
    exact congrFun (eq_of_heq ((Layout.uniform ps S pub).lowered.at_instance _ i δ)) x

def Program.uniform (o : Origin w s info ps xs S live pub) (q : Implementation w o.bodies) : Program o :=
  letI := w.types
  ⟨q, Exported.uniform o _, fun [_] => Exported.uniform o _⟩

namespace Origin
variable (o : Origin w s info ps xs S live pub e) (q : Program o)

def slots : Slots w xs.length := ⟨fun i => s.key (xs.get i), o.slot, o.fresh⟩

def primitives : Elaboration.Primitives w :=
  letI := w.types
  o.slots.batchAt (G := e.lowered.fragment) (fun i => ⟨_, e.lowered.symbol i⟩) (fun c => c.2.val) (fun _ => rfl)
    (.ofDecidable fun σ => (inferInstance : DecidableEq {i // (e.lowered.sig i).scheme = σ}))
    q.runtime.model (fun [_] => q.generic.model)

abbrev spec (_o : Origin w s info ps xs S live pub e) (i : Fin xs.length) := e.spec i

def notes : List Note := List.ofFn fun i => .definition (s.key (xs.get i)) (o.spec i)

variable (on : w.rules = some r)

def after : World := record inc (w.install (o.primitives q)) on o.notes

def extension : Extension w (o.after inc q on) :=
  (Extension.install w (o.primitives q) (by simp [on])).comp (recording inc (w.install (o.primitives q)) on o.notes)

theorem recorded : inc.readNotes (w := o.after inc q on) on = List.append o.notes (inc.readNotes on) :=
  record_notes inc (w.install (o.primitives q)) on o.notes

theorem lookup (i) : (o.after inc q on).lookup (s.key (xs.get i)) = some ⟨(o.spec i).lower, .inr (e.lowered.symbol i)⟩ :=
  o.slots.batchAt_lookup _ _ _ _ _ _ i

/-- Extend the interpretation of the actual public symbols by private
workers. Neither a public lookup nor a class note names a worker. -/
def Realized {T : TypeModel} (N : Model (w.frag.sum e.lowered.fragment)) : Prop :=
  ∃ W, ClosedTargets (sides S live pub o.cover e.lowered.instances o.bodies) (((N.reduct Hom.left).sum W).sum (N.reduct Hom.right))

theorem realized_iff {T : TypeModel} (N : Model (w.frag.sum e.lowered.fragment))
    (hd : (N.reduct Hom.left).reduct w.data = Data.model)
    (all : ∀ δ, Solution o.bodies (N.reduct Hom.left) δ) :
    o.Realized N ↔ o.relation ⟨T, N.reduct Hom.left⟩ (N.reduct Hom.right) := by
  unfold Realized
  simp only [o.targets_source_iff _ hd all, exists_eq_left]

theorem realizes {T : TypeModel} (M : Model w.frag) (all : ∀ η, Solution o.bodies M η)
    (v : Exported o (Solution.model all)) : o.Realized (M.sum v.model) :=
  ⟨Solution.model all, (targets _ _ _ _ _ _ _ _ _).mpr ⟨(Solution.model_iff all _).mpr rfl, v.agrees⟩⟩

theorem installed : letI := w.types; o.Realized (o.after inc q on).runtime :=
  letI := w.types
  o.realizes _ q.impl.runtime q.runtime

theorem installed_generic {T : TypeModel} : o.Realized (@World.model (o.after inc q on) T) :=
  o.realizes _ q.impl.generic q.generic

theorem installed_source :
    letI := w.types
    o.relation ⟨w.types, w.runtime⟩ ((o.after inc q on).runtime.reduct Hom.right) :=
  letI := w.types
  (o.relation_iff w.runtime (w.dataLaw (by rw [on]; rfl)) q.impl.runtime _).mpr q.runtime.agrees

end Origin

theorem Origin.exposes {w s ps xs S live pub e} (on : w.rules = some r)
    (o : Origin w s (inventory (inc.readNotes on) s.visible) ps xs S live pub e) (q : Program o)
    (i : Fin xs.length) :
    let v := o.after inc q on
    Classes.Adapter.Exposes v (inventory (inc.readNotes (w := v) on) s.visible).context (s.key (xs.get i))
      ⟨_, .qualified (o.spec i) (.inr (e.lowered.symbol i))⟩ := by
  dsimp only
  rw [o.recorded]
  exact recorded_exposes o.spec i (o.slot i) (o.header i).2.2.1 (o.header i).2.2.2.1 _ _ (o.lookup inc q on i)

inductive Declaration (target : Surface.Target) :
    Elaboration.Frame → Scope → Surface.Decl → Elaboration.Publication → Elaboration.Frame → Prop where
  | group {r D w s d ts ps xs S live pub e} (cls : Component (Classes.Adapter.rules target) r D)
      (on : w.rules = some r)
      (o : Origin w s (inventory (cls.readNotes on) s.visible) ps xs S live pub e) (q : Program o) :
      d.val = .value (.recursive ts (List.ofFn o.binding)) → Elaboration.selected target ts = true →
      Declaration target w.frame s d {values := xs} (o.after cls q on).frame

def rules (t : Surface.Target) : Elaboration.Rules := { target := t, declaration := Declaration t }

def Origin.install {w s ps xs S live pub e} (sub : (rules t).Included r) (on : w.rules = some r)
    (o : Origin w s (inventory (inc.readNotes on) s.visible) ps xs S live pub e) (q : Program o)
    {d : Surface.Decl} {ts} (shape : d.val = .value (.recursive ts (List.ofFn o.binding)))
    (sel : Elaboration.selected t ts = true) : Elaboration.Installation w s d {values := xs} :=
  ⟨_, o.extension inc q on, r, on, sub.2.2.1 _ _ _ _ _ (.group inc on o q shape sel)⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
