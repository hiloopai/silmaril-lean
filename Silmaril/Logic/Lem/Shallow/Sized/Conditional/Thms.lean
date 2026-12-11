module

public import Silmaril.Logic.Lem.Shallow.Sized.Conditional.Meaning
import Silmaril.Proofs.Logic.Lem.Shallow.Sized.Conditional

/-! # Exact admission and satisfaction of scoped length conditions -/

public section
namespace Silmaril.Logic.Lem.Shallow.Sized.Conditional
open Elaboration Core
open Numeric (Assignment Satisfies)
variable {w : World} {ns : Namespace} {e : Surface.ExprNode} {m : Matrix ns e}
  (q : Body w ns e) {T : TypeModel} {r : Rules} (op : Numeric.Adapter.Operations T w r)

/-- Every compatible instantiation gives the same sizes, including at zero. -/
theorem Demand.exact_iff (a : Demand w m) (ν : Assignment m.params.sizes.length) :
    Satisfies a.constraints ν ↔ a.Possible ν :=
  Proofs.exact_iff a ν

/-- All and only assignments compatible with the recorded calls are admitted. -/
theorem Body.admits_iff (ν : Assignment q.matrix.params.sizes.length) :
    Satisfies q.sig.scheme.ranges ν ↔ ∀ a ∈ q.demands, a.Possible ν :=
  Proofs.admits_iff q ν

/-- Recover one Lean argument per size and per universal binder. -/
theorem Body.curried_eq : q.curried op = q.Holds op :=
  Proofs.curried_eq q op

/-- The lexical runtime satisfies every admitted grounding exactly when the source holds. -/
theorem Body.ground_iff :
    (∀ ν, (q.ground op ν).holds (Development.runtime w)) ↔ q.Holds op :=
  Proofs.ground_iff q op

open Numeric.Class.Qualified in
/-- No hidden input can stand in for a missing factory, even under a
nested local binder. Each argument is backed by lexical lookup. -/
theorem Body.factory {ls : Numeric.Source.Locals q.sig} {p}
    (u : Head w q.inventory.notes ns p q.sig) (ν : q.Admitted)
    (args : u.Args ν.val (Numeric.Source.ctx ls ν.val) (binding [] ls ν.val)) (i : u.Index) :
    ∃ k sc sym, (Numeric.Class.factories q.inventory.notes).lookup ((u.need i).path, (u.width i).eval ν.val) = some k ∧
      w.lookup k = some ⟨⟨0, sc⟩, sym⟩ ∧ sc.subst Fin.elim0 = u.domains ν.val i := by
  cases args i with
  | factory k sc sym h l t => exact ⟨k, sc, sym, h, l, t⟩
  | localVar _ h _ => obtain ⟨i, _⟩ := h; exact i.elim0

end Silmaril.Logic.Lem.Shallow.Sized.Conditional
