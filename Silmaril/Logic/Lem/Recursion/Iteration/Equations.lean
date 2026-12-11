module

public import Silmaril.Logic.Lem.Recursion.Iteration.Elaborate
public import Silmaril.Logic.Lem.Recursion.Targets.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Thms
public import Silmaril.Logic.Lem.Development.Source.Thms

/-! # Equations of the original checked iteration arms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core
variable {F : Fragment} {k : Kind} {n l : Nat} {d a t : Ty n} {Γ : Ctx n l}

inductive Row : Kind → Type where
  | zero : Row .bounded
  | succ : Row .bounded
  | tail : Row .unbounded

def Row.type (d a : Ty n) : {k : Kind} → Row k → Ty n
  | _, .succ => .arr .nat (.arr d (iter a))
  | _, _ => .arr d (iter a)

/-- Instantiate the original arm's recursive oracle at the same dictionary. -/
def bind (r : Term F ((Γ.push t).push d) t) : Term (F.sum (Spine.decl (.arr d t))) Γ (.arr d t) :=
  let tie : Term _ Γ (.arr (.arr d t) (.arr (.arr t (.arr d t)) (.arr d t))) :=
    .lam (.lam (.lam (.app (.app (.var 1) (.app (.var 2) (.var 0))) (.var 0))))
  .app (.app tie (Spine.self _)) (.lam (.lam (r.map Hom.left)))

def pin (i : Term F Γ .nat) (u : Term F Γ (.arr d (countdown a))) : Term F Γ (.arr d (iter a)) :=
  let atIndex : Term F Γ (.arr .nat (.arr (.arr d (countdown a)) (.arr d (iter a)))) :=
    .lam (.lam (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))
  .app (.app atIndex i) u

def Arms.sides (g : Hom Data.fragment F) : {k : Kind} → Arms F d a k → (i : Row k) →
    let T := Term (F.sum (Spine.decl (.arr d (k.type a)))) Fin.elim0 (i.type d a)
    T × T
  | _, .bounded z _, .zero =>
    let j := (Data.numeral 0).map (g.comp Hom.left)
    (pin j (Spine.self _), pin j (bind z))
  | _, .bounded _ c, .succ =>
    let j := Term.app (Data.succ.map (g.comp Hom.left)) (.var 0)
    (.lam (pin j (Spine.self _)), .lam (pin j (bind c)))
  | _, .unbounded u, .tail => (Spine.self _, bind u)

/-- Relation on new interpretations. Off-domain solutions of the
unbounded equation need not use the designated point. -/
def Arms.solutions (e : Arms F d a k) : Development.PrimitiveRelation F (Spine.decl (.arr d (k.type a))) :=
  fun M v => letI := M.types; e.Valid (M.terms.sum v)

def RealizedAt (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Source.Binding)
    (after : Elaboration.Frame) : Prop :=
  letI := w.types
  ∃ (b : Source.Binding) (o : Origin w s b) (p : Kernel w.frag o.slot.dict o.state) (q : o.kind.Supply),
    let N := w.runtime.sum (p.table w.runtime q)
    bs = [b] ∧ after = o.output (p.table w.runtime q) ∧ Certified w.data o.arms p ∧
      o.arms.Valid N ∧ ClosedTargets (o.arms.sides w.data) N

end Silmaril.Logic.Lem.Recursion.Iteration
