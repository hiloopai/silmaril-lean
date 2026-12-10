module

public import Silmaril.Logic.Lem.Numeric.Adapter.Expression
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Fixed numeric annotations inside ordinary Lem expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration
open Core (Term Ctx Fragment)

mutual

def sized : Surface.TypeNode → Bool
  | .length _ => true
  | .arrow x y => sized x.val || sized y.val
  | .paren x => sized x.val
  | .tuple ts | .app _ ts => sizedArgs ts
  | _ => false

def sizedArgs : List Surface.Ty → Bool
  | [] => false
  | x :: xs => sized x.val || sizedArgs xs

end

/-- A fixed annotation retains ordinary type parameters but has no bound
size variables. Each embedded polynomial is evaluated in the empty assignment. -/
def ClosedType (ns : Namespace) (ps : List String) (t : Surface.Ty) (a : Core.Ty ps.length) : Prop :=
  ∃ u, Source.TypeIn ns ⟨ps, []⟩ t.val u ∧ u.erase Fin.elim0 = a

def fixedType (ns : Namespace) (ps : List String) (t : Surface.Ty) :
    Check {a // ClosedType ns ps t a} := do
  let ⟨a, valid⟩ ← Source.lowerTypeIn ns ⟨ps, []⟩ (t.span.stop.offset + 1) t
  return ⟨a.erase Fin.elim0, a, valid, rfl⟩

inductive Annotated (F : Fragment) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) :
    Surface.ExprNode → {a : Core.Ty ps.length} → Term F Γ a → List (Premise F ps) → Prop where
  | typed {x ann a} (t : Term F Γ a) : ClosedType ns ps ann a →
      Annotated F ns ps ls Γ (.typed x ann) t [child (ls := ls) x t]
  | lam {p rest x ann a b e} (t : Term F (Γ.push a) b) : distinct (p :: rest) →
      simple p = some (x, some ann) → ns.constructorAt [x.val] = none → ClosedType ns ps ann a →
      Annotated F ns ps ls Γ (.lambda (p :: rest) e) (.lam t)
        [child (ls := x.val :: ls) (curry rest e) t]

def annotationHook {w : World} {r : Rules} (hr : w.rules = some r)
    (permits : ∀ ns ps ls Γ e a t cs, Annotated w.frag ns ps ls Γ e (a := a) t cs →
      r.step w.frame ns ps ls Γ e a t cs) : ExpressionHook w :=
  fun ns ps go ls Γ e hint =>
    match e with
    | ⟨_, .typed x ann⟩ =>
      if sized ann.val then some <| do
        let ⟨a, ha⟩ ← fixedType ns ps ann
        let t ← requireType x.span a (← go ls Γ x (some a))
        return ⟨a, Checked.adaptStep t.term [t.premise] hr
          (permits _ _ _ _ _ _ _ _ (.typed t.term ha)) (by simpa [Checked.premise] using t.lowers)⟩
      else none
    | ⟨_, .lambda (p :: rest) body⟩ =>
      match h : simple p with
      | some (x, some ann) =>
        if sized ann.val then
          if free : ns.constructorAt [x.val] = none then some <| do
            if nodup : distinct (p :: rest) then
              let ⟨a, ha⟩ ← fixedType ns ps ann
              let cod := match hint with | some (.arr _ b) => some b | _ => none
              let ⟨b, t⟩ ← go (x.val :: ls) (Γ.push a) (curry rest body) cod
              return ⟨.arr a b, Checked.adaptStep (.lam t.term) [t.premise] hr
                (permits _ _ _ _ _ _ _ _ (.lam t.term nodup h free ha)) (by simpa [Checked.premise] using t.lowers)⟩
            else reject p.span "duplicate parameter"
          else none
        else none
      | _ => none
    | _ => none

end Silmaril.Logic.Lem.Numeric.Adapter
