module

public import Silmaril.Logic.Lem.Reconstruction.Language.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.Emission
public import Silmaril.Logic.Lem.Reconstruction.Language.Retention
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Thms
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Soundness
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Realization

/-! # Refining a fixed declaration rule by its emitted operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {t : Surface.Target} {D : TypeModel} {g u : Store} {s : Scope}
  {d : Surface.Decl} {p : Publication} {q : Plan d} {w v : World}

/-- Evidence about the *implementation*. In particular, a group can
use compiled pattern projections, simultaneous target equations, or
a least monotone predicate. Qualified bodies use dictionary packing. -/
def Header.Implements (r : Header t g s d p u q) (I : Basis D) (A : Valuation D g) (B : Valuation D u)
    (emitted : q.Value (D := D)) (trees : Option (q.Terms g s) := none) : Prop :=
  match r with
  | .input (x := x) sig .. => I.native (s.key x.val) sig.scheme =
      some (B.plain _ ⟨s.key x.val, by simp [Store.known, Store.add]⟩)
  | .types h => h.Means I.inputs B
  | .settings h => h.Means I.external A.plain B.plain A.qualified B.qualified emitted
  | .rigidModes _ m _ => trees.elim False fun xs => m.Realized xs I.inputs A B emitted
  | .rigidCheckers _ m _ => trees.elim False fun xs => m.Realized xs I.inputs A B emitted
  | .qualified h => h.Realized (fun δ => (I.ops δ).patterns) A.qualified B.qualified emitted
  | .groups h => h.Realized (fun δ => (I.ops δ).patterns) A.plain B.plain A.qualified B.qualified emitted

theorem Header.sound (r : Header t g s d p u q) {I : Basis D} {A : Valuation D g} {B : Valuation D u}
    {bs : q.Value (D := D)} {trees : Option (q.Terms g s)}
    (impl : r.Implements I A B bs trees) : r.Means I A B bs trees := by
  cases r with
  | groups h => exact h.means_of_realized (A := A.plain) (X := A.qualified) impl
  | rigidModes => cases trees <;> first | exact impl | exact Groups.Relations.Rigid.Modes.sound impl
  | rigidCheckers => cases trees <;> first | exact impl | exact Groups.Relations.Rigid.Checkers.sound impl
  | qualified h => exact h.means_of_realized _ _ _ _ impl
  | input | types | settings => exact impl

/-- There is one interpretation for all assignments of all operands.
The continuation fixes the reduct to the preceding frame. -/
def Installed.Realized (x : Installed t g s d p u) (I : Basis D) (i : Extension w v)
    (f : Symbols g w) (b : Symbols u v) (es : Plan.Emissions x.terms f) (M : @Model D v.frag) : Prop :=
  (∀ j ν, (es j ν).Realized I.inputs (M.reduct i.hom)) ∧
    x.header.Implements I (f.read (M.reduct i.hom)) (b.read M) (Plan.values es (M.reduct i.hom)) (some x.terms)

theorem Installed.sound (x : Installed t g s d p u) {I : Basis D} {i : Extension w v} {f : Symbols g w}
    {b : Symbols u v} {es : Plan.Emissions x.terms f} {M : @Model D v.frag}
    (law : x.Realized I i f b es M) : x.Means I (f.read (M.reduct i.hom)) (b.read M) := by
  refine ⟨f.retains b i M, ?_⟩
  rw [← Plan.values_eq es law.1]
  exact x.header.sound law.2

def Demand.whole (c : Demand) (w : World) (ns : Namespace) : Whole.Context :=
  ⟨c.params, c.locals, c.ctx, c.type, Packet w ns c.params⟩

def Plan.whole (q : Plan d) (w : World) (ns : Namespace) : Whole.Plan d := fun i =>
  ⟨(q i).Index, (q i).populated, fun ν => ((q i).context ν).whole w ns⟩

def profile (t : Surface.Target) : Whole.Profile where
  forms := Packet
  install := fun {w _} _ s d p a =>
    ∃ g u, ∃ x : Installed t g s d p u, a = x.plan.whole w s.visible

def Installed.whole (x : Installed t g s d p u) (i : Extension w v) {f : Symbols g w}
    (es : Plan.Emissions x.terms f) : Whole.Installation (profile t).install i s d p :=
  ⟨_, ⟨g, u, x, rfl⟩, fun j ν => (es j ν).tree⟩

/-- The installation law binds the actual Whole trees to the exact
source terms and to a realized implementation of this publication. -/
def alignment (t : Surface.Target) (I : Basis D) : Whole.Alignment (profile t) where
  code := fun _ _ _ => Packet.emit
  ok := fun _ _ _ => Packet.permitted
  install := fun {w v i s d p} z =>
    ∃ (hd : v.types = D) (g u : Store) (x : Installed t g s d p u)
      (f : Symbols g w) (b : Symbols u v) (es : Plan.Emissions x.terms f),
      z = x.whole i es ∧ x.Realized I i f b es (v.runtimeAt hd)

end Silmaril.Logic.Lem.Reconstruction.Language
