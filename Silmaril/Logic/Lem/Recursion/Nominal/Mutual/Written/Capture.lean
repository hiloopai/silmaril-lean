module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Mixed
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Trailing

/-! # A certificate over the frozen frame of a declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration Reconstruction.Expression
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}

/-- A declaration policy sees only a frame. Keep the corresponding
world, the Standard imports, and syntactic evidence at every row. -/
inductive Capture (x : Layout P t s d) : (f : Elaboration.Frame) → x.Terms f.frag → Type 1 where
  | read (w : World) (v : ScopeData w) (profile : v.target = t ∧ v.profile.groups = P)
      (b : x.Terms w.frag) (m : Option (MapSymbol w.frag)) :
      MapLaw (w := w) w.runtime m → (z : Certificate x b m (v.code s.visible) (v.ready s.visible)) →
        Boundaries x.rows z.trees → Capture x w.frame b

namespace Capture
variable {x : Layout P t s d} {q : Elaboration.Frame} {b : x.Terms q.frag}

/-- The expression rules live on a World. Declaration policies see
only its frame, which retains the lookup, schemes, bodies and runtime. -/
def world (u : Capture x q b) : World := by
  cases u with | read w _ _ _ _ _ _ _ => exact w

theorem frame_eq (u : Capture x q b) : u.world.frame = q := by cases u; rfl

def term (u : Capture x q b) (i : x.family.Id) (c : x.family.G.Tag i) :
    Term u.world.frag (ctx (x.rows.env i c)) (x.family.out i) := by
  cases u with | read w v _ _ _ _ cert _ => exact (cert.trees i c).emit (v.code s.visible)

theorem lowers (u : Capture x q b) (i : x.family.Id) (c : x.family.G.Tag i) :
    Lowers u.world s.visible [] (locals (x.rows.env i c)) (ctx (x.rows.env i c))
      (x.rows.rhs i c).val (x.family.out i) (u.term i c).erase := by
  cases u with | read w v _ _ _ _ cert _ => exact cert.lowers (v.licensed _) i c

def forms (u : Capture x q b) : Forms [] := by
  cases u with | read w v _ b m law c _ => exact v.forms s.visible

def trees (u : Capture x q b) : Trees x.rows q.lookup u.forms := by
  cases u with | read w v _ b m law c _ => exact c.trees

theorem boundaries (u : Capture x q b) : Boundaries x.rows u.trees := by
  cases u with | read _ _ _ _ _ _ _ h => exact h

noncomputable def meaningAt (u : Capture x q b) (M : @Model q.types q.frag) (δ : TyEnv 0) :
    Handler u.forms (@Site.Value [] q.types δ) := by
  cases u with | read w v _ _ _ _ _ _ => exact v.meaningAt s.visible M δ

noncomputable def meaning (u : Capture x q b) (δ : TyEnv 0) : Handler u.forms (@Site.Value [] q.types δ) :=
  u.meaningAt q.runtime δ

variable (u : Capture x q b)

/-- A map law is needed only when the reader selected a mapping slot. -/
def Laws (M : @Model q.types q.frag) : Prop := by
  cases u with | read w v _ _ m _ _ _ => exact v.Laws s.visible M ∧ MapLaw (w := w) M m

theorem runtime_laws : u.Laws q.runtime := by
  cases u with | read _ v _ _ _ law _ _ => exact ⟨v.runtime_laws s.visible, law⟩

theorem equationsAt {M : @Model q.types q.frag} (law : u.Laws M)
    (h : x.family.G.Realizes q.types) (δ : TyEnv 0) (f : x.family.Table (I := q.types) δ) :
    Equations u.trees M δ (u.meaningAt M δ) h f ↔ f = (x.code b).run δ M h := by
  cases u with | read _ v _ _ _ _ cert _ =>
    exact cert.equations_iff law.1.data law.1.lists law.2 (v.realizesAt _ law.1 δ) h f

variable (h : x.family.G.Realizes q.types) (δ : TyEnv 0)
  (f : x.family.Table (I := q.types) δ) (i : x.family.Id) (c : x.family.G.Tag i)
  (xs : Inputs (I := q.types) δ x.family i c) (vs : x.family.Args (I := q.types) δ)

theorem evaluateAt {M : @Model q.types q.frag} (law : u.Laws M) :
    u.trees.rhs M δ (u.meaningAt M δ) h f i c xs vs =
      (x.code b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard f (xs j)) := by
  cases u with | read _ v _ _ _ _ cert _ =>
    exact cert.evaluate law.1.data law.1.lists law.2 (v.realizesAt _ law.1 δ) h f i c xs vs

theorem evaluate : u.trees.rhs q.runtime δ (u.meaning δ) h f i c xs vs =
    (x.code b i c).eval δ q.runtime xs vs (fun j r => r.value δ Collect.standard f (xs j)) :=
  u.evaluateAt h δ f i c xs vs u.runtime_laws

theorem equations_iff : Equations u.trees q.runtime δ (u.meaning δ) h f ↔ f = (x.code b).run δ q.runtime h :=
  u.equationsAt u.runtime_laws h δ f

end Capture
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
