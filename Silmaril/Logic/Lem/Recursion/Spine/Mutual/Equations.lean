module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Source

/-! # Reading the curried equations in a single varying interpretation -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Origin
open Core Elaboration
open Recursion.Clauses.Written (Meanings Assumptions designated)
variable {w v : World} {s : Scope} {t : Surface.Target} {bs : List Source.Binding}
  (o : Origin w s t bs) {T : TypeModel} {M : Model w.frag} {m : Meanings o.lex s o.ps T}
  (h : Assumptions o.lex s o.ps M m) (Y : Model o.S.fragment)

include h in
/-- This comparison holds even at candidates violating the equations. -/
theorem row_eq (δ : TyEnv o.ps.length) (f : Env δ (HigherOrder.Mutual.ctx o.S)) (i xs) :
    o.row M m δ f i xs = o.code.row M δ f i xs := by
  cases xs with
  | nil => exact (congrFun ((o.base i).eval h.1 h.2.1 (h.2.2 δ)).symm f).trans (Ordered.weaken_eval M δ f _)
  | cons x xs => exact congrFun ((o.step i).eval h.1 h.2.1 (h.2.2 δ)).symm _

include h in
theorem valid_iff : o.Equations M m Y ↔ o.code.Valid M Y := by
  exact forall_congr' fun δ => forall_congr' fun i => forall_congr' fun xs =>
    Iff.of_eq (congrArg (fun z => (o.pos i).At xs (Y _ (.fn i) δ) ((o.pos i).ignore z)) (o.row_eq h δ _ i xs))

include h in
theorem unique : o.Equations M m Y ↔ Y = o.code.model M :=
  (o.valid_iff h Y).trans (o.code.valid_iff o.smaller Y)

include h in
theorem targets_iff : o.targets M Y ↔ o.Equations M m Y :=
  (o.code.targets_iff _ _ _ h.1 h.2.1 Y).trans (o.valid_iff h Y).symm

theorem lookup (i) : (w.install o.batch).lookup (s.key ((names bs).get i)) =
    some ⟨o.S.scheme i, .inr (.fn i)⟩ := o.slots.batch_lookup _ _ _ i

theorem named (e : Extension (w.install o.batch) v) (i) :
    v.lookup (s.key ((names bs).get i)) = some ⟨o.S.scheme i, e.hom _ (.inr (.fn i))⟩ :=
  e.lookup (o.lookup i)

/-- The batch installed in the actual link solves the source and target
equations. A termination directive supplies none of these facts. -/
theorem installed :
    letI := w.types
    let Y := (w.install o.batch).runtime.reduct Hom.right
    o.Equations w.runtime (o.lex.meaning s _) Y ∧ o.targets w.runtime Y :=
  letI := w.types
  let ok := (o.unique (designated o.lex _) _).mpr rfl
  ⟨ok, (o.targets_iff (designated o.lex _) _).mpr ok⟩

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Origin
