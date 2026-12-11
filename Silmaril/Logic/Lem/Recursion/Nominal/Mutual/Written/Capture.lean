module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Mixed

/-! # A certificate over the frozen frame of a declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration Reconstruction.Expression
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}

/-- A declaration policy sees only a frame. Keep the corresponding
world, the Standard imports, and syntactic evidence at every row. -/
inductive Capture (x : Layout P t s d) : (f : Elaboration.Frame) → x.Terms f.frag → Type 1 where
  | read (w : World) (v : ScopeData w) (b : x.Terms w.frag) (m : Option (MapSymbol w.frag)) :
      MapLaw (w := w) w.runtime m → Certificate x b m (v.code s.visible) (v.ready s.visible) →
        Capture x w.frame b

namespace Capture
variable {x : Layout P t s d} {q : Elaboration.Frame} {b : x.Terms q.frag}

def forms (u : Capture x q b) : Forms [] := by
  cases u with | read w v b m law c => exact v.forms s.visible

def trees (u : Capture x q b) : Trees x.rows q.lookup u.forms := by
  cases u with | read w v b m law c => exact c.trees

noncomputable def meaning (u : Capture x q b) (δ : TyEnv 0) : Handler u.forms (@Site.Value [] q.types δ) := by
  cases u with | read w v b m law c => exact v.meaning s.visible δ

variable (u : Capture x q b) (h : x.family.G.Realizes q.types) (δ : TyEnv 0)
  (f : x.family.Table (I := q.types) δ) (i : x.family.Id) (c : x.family.G.Tag i)
  (xs : Inputs (I := q.types) δ x.family i c) (vs : x.family.Args (I := q.types) δ)

theorem evaluate : u.trees.rhs q.runtime δ (u.meaning δ) h f i c xs vs =
    (x.code b i c).eval δ q.runtime xs vs (fun j r => r.value δ Collect.standard f (xs j)) := by
  cases u with | read w v _ _ law cert =>
    have on : w.rules.isSome := by simp [v.active]
    exact cert.evaluate (w.dataLaw on) (w.listsLaw on) law (v.realizes _ δ) h f i c xs vs

theorem equations_iff : Equations u.trees q.runtime δ (u.meaning δ) h f ↔ f = (x.code b).run δ q.runtime h := by
  cases u with | read w v _ _ law cert =>
    have on : w.rules.isSome := by simp [v.active]
    exact cert.equations_iff (w.dataLaw on) (w.listsLaw on) law (v.realizes _ δ) h f

end Capture
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
