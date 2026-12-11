module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Weakening

public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
open Core Elaboration Expression
open Elaboration.Shape (Locals)
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String}
    {X : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
    {δ : Locals Γ} {k : TupleShape.Key a} {keys : Schemes} {R : Rule X}

private theorem var {path : Surface.Path} {i}
    (bare : path.rest = []) (found : ls.finIdxOf? path.root.val = some i) (eq : Γ i = a) :
    Tracks keys R (eq ▸ Tree.var (Γ := Γ) (X := X) (ns := ns) (get := get) bare found) δ k ↔
      (eq ▸ δ.get i) = some k := by
  cases eq
  rfl

theorem move (t : Tree get ns ps X ls Γ e a) {S : String → Prop} (plain : t.UsesOnly S)
    (r : Move ls Γ) (p : t.Plan r) {δ' : Locals r.ctx}
    (slots : ∀ i, ((r.ren i).2 ▸ δ'.get (r.ren i).val) = δ.get i) :
    Tracks keys R (t.move r p) δ' k ↔ Tracks keys R t δ k := by
  induction t generalizing S with
  | form => exact plain.elim
  | @var ls Γ path i h idx =>
    rw [Tree.move, var, slots]
    rfl
  | global | bool | nil => rfl
  | paren _ i | block _ i | binop _ i | cons _ i => exact i plain r p slots
  | typed _ _ i => exact and_congr_right fun _ => i plain r p slots
  | lam _ _ _ i =>
    refine exists_congr fun x => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun _ => i plain _ p ?_
    exact fun j => Fin.cases rfl slots j
  | letIn _ _ _ i j =>
    refine exists_congr fun x => and_congr (i plain.1 _ p.1 slots) (j plain.2 _ p.2 ?_)
    exact fun l => Fin.cases rfl slots l
  | app _ _ i j =>
    exact exists_congr fun _ => and_congr (i plain.1 _ p.1 slots) (j plain.2 _ p.2 slots)
  | pair _ _ i j | tuple _ _ i j =>
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr (i plain.1 _ p.1 slots) (j plain.2 _ p.2 slots)
  | list _ _ i j =>
    exact exists_congr fun _ => and_congr_right fun _ =>
      and_congr (i plain.1 _ p.1 slots) (j plain.2 _ p.2 slots)
  | ite _ _ _ i j l =>
    exact and_congr (i plain.1 _ p.1 slots)
      (and_congr (j plain.2.1 _ p.2.1 slots) (l plain.2.2 _ p.2.2 slots))

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
