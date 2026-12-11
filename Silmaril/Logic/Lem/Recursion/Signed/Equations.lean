module

public import Silmaril.Logic.Lem.Development.Primitives.Thms
public import Silmaril.Logic.Lem.Recursion.Signed.Source
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
public import Silmaril.Logic.Lem.Recursion.Targets.Thms

/-! # Signed source equations with the recursive name restored -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Core

variable {F : Fragment} {a i : Ty 0} (u : Body F a i)

def sides (_ : Unit) :
    let T := Closed (F.sum (Spine.decl (type a i))) (type a i)
    T × T := (Spine.self _, Spine.bindSelf u)

def solutions : Development.PrimitiveRelation F (Spine.decl (type a i)) := fun M v =>
  letI := M.types
  (∃ (h : @V M.types i = Int) (p : Program F a), p.Validates M.terms h u) ∧ Valid u (M.terms.sum v)

theorem Origin.lookup {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (q : Checked w o.body) :
    (w.install (o.primitives q)).lookup (s.key (Source.name b)) = some ⟨⟨0, o.ty⟩, .inr .fresh⟩ := by
  simp only [Elaboration.World.install, Elaboration.World.batch, Origin.primitives, Origin.batch, Plan.names, ite_true]
  rfl

def RealizedAt (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Source.Binding)
    (after : Elaboration.Frame) : Prop :=
  letI := w.types
  ∃ (b : Source.Binding) (o : Origin w s b) (q : Checked w o.body),
    let N := w.runtime.sum (q.program.table w.runtime q.carrier)
    bs = [b] ∧ after = (w.install (o.primitives q)).frame ∧ Valid o.body N ∧ ClosedTargets (sides o.body) N

end Silmaril.Logic.Lem.Recursion.Signed
