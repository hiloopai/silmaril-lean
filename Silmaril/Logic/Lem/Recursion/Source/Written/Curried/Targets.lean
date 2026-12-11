module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Whole

/-! # The selected equations in the three target interpretations -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core Reconstruction.Expression
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding} {ps pre : List String} {a t : Ty ps.length}
  {I : TypeModel} (M : Model w.frag) (hd : M.reduct w.data = Data.model) (hl : M.reduct w.lists = Lists.model)

include hd hl in
theorem list_targets (o : Spine.Origin w s b) (q : Parameters (ps := o.sig.params) b [] o.sig.result)
    (r : Parts s (list o.toPlan)) (m : ∀ δ, Handler r.forms (Site.Value δ))
    (ok : ∀ δ, Realizes M δ r.code r.ok (m δ)) (T : Model (Spine.decl o.sig.result)) :
    o.arms.Targets w.lists (M.sum T) ↔ r.Equation q M m T :=
  (o.targets_iff (M.sum T) hl).trans ((r.equation_iff q M hd hl m ok T).trans (list_iff o M T)).symm

include hd hl in
/-- The unreduced equations retain the actual scoped constructor.
No constructor law is needed for the equivalence. -/
theorem ordered_targets (k : Spine.Ordered.Template w.frame s b ps a t)
    (q : Parameters (ps := ps) b (dictionaries k) t) (r : Parts s (ordered k))
    (m : ∀ δ, Handler r.forms (Site.Value δ)) (ok : ∀ δ, Realizes M δ r.code r.ok (m δ))
    (T : Model (Spine.decl t)) :
    k.original.Targets w.lists (M.sum T) ↔ r.Equation q M m T :=
  (k.targets_iff (M.sum T) hd hl).trans ((r.equation_iff q M hd hl m ok T).trans
    (ordered_iff M k (ordered_premises k ▸ r.checked) T)).symm

include hd hl in
theorem natural_targets (o : NatMatch.Plan w.frame s b) (q : Parameters (ps := [o.param]) b [] o.kind.type)
    (r : Parts s (natural o)) (m : ∀ δ, Handler r.forms (Site.Value δ))
    (ok : ∀ δ, Realizes M δ r.code r.ok (m δ)) (T : Model (Spine.decl o.kind.type)) :
    o.arms.Targets w.data (M.sum T) ↔ r.Equation q M m T :=
  (o.arms.targets_iff w.data (M.sum T) hd).trans ((r.equation_iff q M hd hl m ok T).trans (natural_iff M o T)).symm

include hd hl in
theorem indexed_targets (o : Signed.Plan w.frame s b) (q : Parameters (ps := []) b [] o.ty)
    (r : Parts s (indexed o)) (m : ∀ δ, Handler r.forms (Site.Value δ))
    (ok : ∀ δ, Realizes M δ r.code r.ok (m δ)) (T : Model (Spine.decl o.ty)) :
    ClosedTargets (Signed.sides o.body) (M.sum T) ↔ r.Equation q M m T :=
  (Signed.targets_iff _ _).trans ((r.equation_iff q M hd hl m ok T).trans (indexed_iff M o T)).symm

include hd hl in
theorem iteration_targets (o : Iteration.Plan w.frame s b) (q : Parameters (ps := o.ps) b [o.slot.name] o.slot.type)
    (r : Parts s (iterate o)) (m : ∀ δ, Handler r.forms (Site.Value δ))
    (ok : ∀ δ, Realizes M δ r.code r.ok (m δ)) (T : Model (Spine.decl o.slot.type)) :
    ClosedTargets (o.arms.sides w.data) (M.sum T) ↔ r.Equation q M m T :=
  (o.arms.targets_iff w.data (M.sum T) hd).trans ((r.equation_iff q M hd hl m ok T).trans (iterate_iff M o T)).symm

open Iteration
variable {slot : Spine.Ordered.Qualified.Slot w.frame s b ps (iter a)}
  (fresh : w.lookup (s.key (Source.name b)) = none) (u : Base w.frag slot.dict (iter a))
  (e : Surface.Expr) (shape : ∃ x, Elaboration.bindingRhs b = some (x, e))

include hd hl in
/-- Extending the least graph is necessary. On a divergent path,
the total function must also be constant across each recursive edge. -/
theorem unbounded_iff (q : Parameters (ps := ps) b [slot.name] slot.type)
    (r : Parts s (iterate ⟨ps, .unbounded, a, slot, fresh, .unbounded e shape, .unbounded u⟩))
    (m : ∀ δ, Handler r.forms (Site.Value δ)) (ok : ∀ δ, Realizes M δ r.code r.ok (m δ))
    (p : Kernel w.frag slot.dict a) (verified : Iteration.Certified w.data (.unbounded u) p)
    (T : Model (Spine.decl slot.type)) :
    r.Equation q M m T ↔ ∀ δ dm f, let L := p.loop M δ dm f
      let h := T _ .fresh δ dm f
      L.Completes h ∧ ∀ x, ¬L.Domain x → h x = h (L.next x) :=
  (((r.equation_iff q M hd hl m ok T).trans (iterate_iff M ⟨ps, .unbounded, a, slot, fresh, .unbounded e shape, .unbounded u⟩ T)).trans
    (p.unbounded_iff M _ (verified.validates M hd) T)).trans
      (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => Loop.solves_iff ..)

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
