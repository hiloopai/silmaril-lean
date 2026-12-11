module

public import Silmaril.Logic.Lem.Sugar.Source.Check
public import Silmaril.Logic.Lem.Sugar.Thms

/-! # Contract of the per-expression source hook -/

public section
namespace Silmaril.Logic.Lem.Sugar
open Core Pattern Source

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat} {C : Child F n}

theorem Source.mem_implicitNames (ns : Elaboration.Namespace) (locals : List String)
    (e : Surface.Expr) (x : String) :
    x ∈ implicitNames ns locals e ↔
      x ∈ candidates e ∧ x ∉ locals ∧ ns.values.lookup x = none := by
  simp [implicitNames, List.mem_eraseDups]

/-- A derivation for the original source tree and the complete graph of its
result at every type assignment. Children retain the supplied judgment C. -/
@[expose] def Source.Implements (R : Config M n) (C : Child F n) (l : Locals n)
    (src : Surface.ExprNode) {a : Ty n} (t : Term F l.ctx a) : Prop :=
  ∃ e, From R C l src e ∧ t = e.lower R.library ∧
    ∀ δ ρ v, t.eval M δ ρ = v ↔ e.Denotes δ ρ v

theorem Source.Checked.implements {R : Config M n} {l : Locals n} {src : Surface.ExprNode}
    {a : Ty n} (e : Checked R C l src a) : Implements R C l src (e.val.lower R.library) :=
  ⟨e.val, e.property, rfl, fun δ ρ v => e.val.lower_iff R.library δ ρ v⟩

/-- No higher syntax remains in the returned term. Errors retain their source spans. -/
def lower (R : Config M n) (go : Recur C) (hint : Hints n) (l : Locals n)
    (src : Surface.Expr) (a : Ty n) :
    Result {t : Term F l.ctx a // Implements R C l src.val t} := do
  let e ← check R go hint l src a
  return ⟨e.val.lower R.library, e.implements⟩

end Silmaril.Logic.Lem.Sugar
