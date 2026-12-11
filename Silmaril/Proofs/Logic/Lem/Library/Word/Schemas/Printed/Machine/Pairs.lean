module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Check

/-! # Agreement of the two sides of a Machine_word comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Proofs
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) {a : Ty 0}

theorem operand_eq {q p} (x : OperandsMatch d c q p) : eval d q = value d c p := by
  refine (congrArg (eval d) x.source.form).trans (?_ : _ = _)
  refine Eq.trans ?_ (congrArg (value d c) x.printed.form.symm)
  rw [x.head]
  change eval d x.source.op (eval d x.source.lhs) (eval d x.source.rhs) =
    value d c (embed d (.rel x.rel)) (value d c x.printed.lhs) (value d c x.printed.rhs)
  rw [embed_eq, x.op, x.left, x.right]; rfl

theorem complement_eq (u : Source d .bool) : eval d (complement d u) = !(eval d u) := by
  unfold complement; rw [beta_eq]
  change eval d (Linked.complement d).term (eval d u) = _
  rw [show eval d _ = _ from (Linked.complement d).law _]
  have h (b : Bool) : (Linked.complement d).closed b = !b := by cases b <;> rfl
  exact h _

theorem paired_eq {q p} (z : Paired d c q p) : eval d q = value d c p := by
  cases z with
  | plain z => exact operand_eq d c z
  | @negated x y z =>
    rw [complement_eq]
    change _ = value d c (embed d .neg) (value d c y)
    rw [embed_eq, operand_eq d c z]; rfl

open Numbers.Emitted (Operands)

theorem sameOperands {p : Source d .bool} {a b} (x : Operands a p) (y : Operands b p) :
    a = b ∧ HEq x.lhs y.lhs ∧ HEq x.rhs y.rhs := by
  have h := x.form.symm.trans y.form
  obtain ⟨rfl, op, args⟩ := Term.app.inj h
  exact ⟨rfl, (Term.app.inj (eq_of_heq op)).2.2, args⟩
theorem fieldOperands {q p z} (f : Field d q z)
    (x : OperandsMatch d c (Directives.Linker.beta q.term) p) :
    ∃ w : val d x.arg = BitVec 16,
      cast w (value d c x.printed.lhs) = z ∧ cast w (value d c x.printed.rhs) = z := by
  rcases x with ⟨a, s, r, rel, head, op, l, h⟩
  obtain ⟨rfl, l', h'⟩ := sameOperands d s f.equality.args
  have left : value d c r.lhs = eval d f.equality.args.lhs := l.symm.trans (congrArg _ (eq_of_heq l'))
  have right : value d c r.rhs = eval d f.equality.args.rhs := h.symm.trans (congrArg _ (eq_of_heq h'))
  exact ⟨f.width, (congrArg _ left).trans f.lhs, (congrArg _ right).trans f.rhs⟩

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Proofs
