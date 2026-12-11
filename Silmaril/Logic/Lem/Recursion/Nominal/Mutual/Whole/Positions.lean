module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Bodies
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Positions

/-! # Position of every nominal operand in the original declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v}

theorem bijective {a : Family} {bs : List (Surface.Binding Surface.Expr)} (u : Rows a s bs) :
    Function.Bijective (position u) := Proofs.bijective u

variable (x : Layout P t s d.val)

theorem operands_eq : Reconstruction.Whole.operands d.val = x.bs.map (·.body) := by
  obtain ⟨_, site, _⟩ := x.site
  exact congrArg Reconstruction.Whole.operands site

theorem length_eq : x.bs.length = (Reconstruction.Whole.operands d.val).length := by
  rw [operands_eq x, List.length_map]

/-- Convert constructor or member indices to physical operand positions. -/
noncomputable def order : Slot x.rows ≃ Fin (Reconstruction.Whole.operands d.val).length :=
  (Equiv.ofBijective _ (bijective x.rows)).trans (finCongr (length_eq x))

theorem at_order (k : Slot x.rows) :
    (x.bs.get (position x.rows k)).body = (Reconstruction.Whole.operands d.val).get (order x k) := by
  change (x.bs[(position x.rows k).val]).body = (Reconstruction.Whole.operands d.val)[(position x.rows k).val]'_
  simp only [operands_eq x, List.getElem_map]

variable {X : Reconstruction.Expression.Forms []} {ts : Written.Trees x.rows w.lookup X} (b : Heads x.rows ts)

noncomputable def original (j : Fin (Reconstruction.Whole.operands d.val).length) :
    Operand w s.visible ((Reconstruction.Whole.operands d.val).get j).val :=
  let k := (order x).symm j
  (operand x.rows ts b k).move (congrArg (·.val) ((at_order x k).trans
    (congrArg (Reconstruction.Whole.operands d.val).get ((order x).apply_symm_apply j))))

private theorem move_eq {k l : Slot x.rows} {e : Surface.ExprNode} (eq : k = l)
    (hk : (x.bs.get (position x.rows k)).body.val = e) (hl : (x.bs.get (position x.rows l)).body.val = e) :
    (operand x.rows ts b k).move hk = (operand x.rows ts b l).move hl := by cases eq; rfl

theorem original_at (k : Slot x.rows) :
    original x b (order x k) = (operand x.rows ts b k).move (congrArg (·.val) (at_order x k)) :=
  move_eq x b ((order x).symm_apply_apply k) _ _

noncomputable def plan : Reconstruction.Whole.Plan d :=
  fun j => .single (original x b j).context

noncomputable def trees : (plan x b).Trees w s := fun j _ => (original x b j).tree

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
