module

public import Silmaril.Logic.Lem.Development.Primitives.Thms
public import Silmaril.Logic.Lem.Recursion.NatMatch.Elaborate
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
public import Silmaril.Logic.Lem.Recursion.Targets.Thms

/-! # Target equations for all literal and offset arms of a curried nat match -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core

variable {F : Fragment} {k : Kind} {d : Nat} {Γ : Ctx 1 d}

/-- Reorder the inputs only to quantify the other arguments extensionally. -/
def Kind.pinTerm : (k : Kind) → Term F Γ (.arr .nat (.arr k.type k.rest))
  | .repeat => .lam (.lam (.app (.var 0) (.var 1)))
  | .generate => .lam (.lam (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))
  | .square => .lam (.lam (.lam (.lam (.lam
      (.app (.app (.app (.app (.var 3) (.var 2)) (.var 1)) (.var 0)) (.var 4))))))

def Kind.add (g : Hom Data.fragment F) : Kind → Term F (one (.nat : Ty 1)) .nat
  | .repeat | .generate => .app (Data.succ.map g) (.var 0)
  | .square => .app (Data.succ.map g) (.app (Data.succ.map g) (.var 0))

abbrev RowId (k : Kind) := Option (Fin k.offset)

def Kind.rowType (k : Kind) : RowId k → Ty 1
  | some _ => k.rest
  | none => .arr .nat k.rest

/-- Each right side substitutes the exported symbol into the original
checked arm. The last equality abstracts the actual offset binder. -/
def Arms.sides (e : Arms F k) (g : Hom Data.fragment F) (i : RowId k) :
    let T := Term (F.sum (Spine.decl k.type)) Fin.elim0 (k.rowType i)
    T × T :=
  match i with
  | some j =>
    let pin := Term.app k.pinTerm ((Data.numeral j.val).map (g.comp Hom.left))
    (.app pin (Spine.self _), .app pin (Spine.bindSelf (e.base j)))
  | none =>
    let pin := Term.app k.pinTerm (k.add (g.comp Hom.left))
    (.lam (.app pin (Spine.self _)), .lam (.app pin (Spine.bindSelf e.step)))

def Arms.Targets {I : TypeModel} (e : Arms F k) (g : Hom Data.fragment F)
    (N : Model (F.sum (Spine.decl k.type))) : Prop :=
  ClosedTargets (e.sides g) N

/-- A changed model may use a different test. Require a valid
one-step reduction in that model and the original equations. -/
def Arms.solutions (e : Arms F k) : Development.PrimitiveRelation F (Spine.decl k.type) := fun M v =>
  letI := M.types
  (∃ q : Program F k, q.Validates M.terms e) ∧ e.Valid (M.terms.sum v)

theorem Origin.lookup {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (q : Program w.frag o.kind) :
    (w.install (o.primitives q)).lookup (s.key (Source.name b)) = some ⟨⟨1, o.kind.type⟩, .inr .fresh⟩ := by
  simp only [Elaboration.World.install, Elaboration.World.batch, Origin.primitives, Origin.batch, Plan.names, ite_true]
  rfl

def RealizedAt (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Source.Binding)
    (after : Elaboration.Frame) : Prop :=
  letI := w.types
  ∃ (b : Source.Binding) (o : Origin w s b) (q : Program w.frag o.kind),
    let N := w.runtime.sum (q.table w.runtime)
    bs = [b] ∧ after = o.output (q.table w.runtime) ∧ q.Validates w.runtime o.arms ∧
      o.arms.Valid N ∧ o.arms.Targets w.data N

end Silmaril.Logic.Lem.Recursion.NatMatch
