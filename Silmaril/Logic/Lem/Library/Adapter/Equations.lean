module

public import Silmaril.Logic.Lem.Library.Adapter.Symbols

/-! # Boolean equations in the actual preceding linker scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration Boolean

def applyIn (w : World) (o : Op) (b : Body w.frag ⟨0, o.ty⟩) (x y : Bool) : Bool :=
  letI := w.types
  match o, b with
  | .neg, u => u.value w.runtime Fin.elim0 x
  | .bin _, u => u.value w.runtime Fin.elim0 x y

/-- Every input has a winning source row. The relation is independent
of pattern compilation, the fallback and the expression checker. -/
def TruthTable (o : Op) (rhs : Surface.Expr) : Prop :=
  letI := TypeModel.unit
  ∃ rows cs, o.rows? rhs = some rows ∧ resolver.arms [] o.input .bool literalBody rows = .ok cs ∧
    ∀ x y, ∃ i, Pattern.First (l := []) Fin.elim0 (fun j => j.elim0)
      ((o.argument x y).value patternModel Fin.elim0) cs i (o.result x y)

inductive Equation (ns : Namespace) (o : Op) (rhs : Surface.Expr) : Frame → Prop where
  | table {w} : ns.symbols.constructors = [] → TruthTable o rhs → Equation ns o rhs w
  | body (w : World) (u : Body w.frag ⟨0, o.ty⟩) :
      Lowers w ns [] [] Fin.elim0 rhs.val o.ty u.erase →
      (∀ x y, applyIn w o u x y = o.result x y) → Equation ns o rhs w.frame

def equation (w : World) (ns : Namespace) (o : Op) (rhs : Surface.Expr)
    (go : Recur w ns []) : Check (PLift (Equation ns o rhs w.frame)) :=
  letI := TypeModel.unit
  match shape : o.rows? rhs with
  | some rows =>
    if plain : ns.symbols.constructors = [] then
      match resolved : resolver.arms [] o.input .bool literalBody rows with
      | .error err => .error err
      | .ok cs =>
        if h : ∀ x y, run o cs x y = some (o.result x y) then
          .ok ⟨.table plain ⟨rows, cs, shape, resolved, fun x y =>
            (Pattern.compile_iff (l := []) resolver.data Fin.elim0 (fun j => j.elim0)
              (o.argument x y) (.bool false)).mp (h x y)⟩⟩
        else reject rhs.span "incomplete or incorrect Bool truth table"
    else reject rhs.span "ambiguous constructors in Bool table"
  | none => do
    let u ← requireType (ps := []) rhs.span o.ty (← go [] Fin.elim0 rhs (some o.ty))
    if h : ∀ x y, applyIn w o u.term x y = o.result x y then
      return ⟨.body w u.term u.lowers h⟩
    else reject rhs.span "incorrect Bool equation"

end Silmaril.Logic.Lem.Library.Adapter
