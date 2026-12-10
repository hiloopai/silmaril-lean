module

public import Silmaril.Logic.Lem.Resolution.Thms

/-! # One implicit tree with two typed lowerings -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Resolution

open Core

/-- The AST of `(fun x -> true) []` with locations omitted. -/
def hidden : Surface.ExprNode :=
  let x : Surface.Pattern := ⟨default, .app ⟨⟨default, "x"⟩, []⟩ []⟩
  let f : Surface.Expr := ⟨default, .lambda [x] ⟨default, .lit (.bool true)⟩⟩
  .app ⟨default, .paren f⟩ ⟨default, .list []⟩

def implicitTree (w : World) : Inference.Expr w.frag 0 :=
  .app (.lam (.bool true)) (.global (w.lists _ .nil))

def instanceAt (w : World) (a : Ty 0) : Term w.frag (Fin.elim0 : Ctx 0 0) .bool :=
  .app (.lam (.bool true)) ((Lists.nil a).map w.lists)

theorem hidden_resolves (w : World) : Resolved w (.mk [] [] []) [] hidden (implicitTree w) := by
  refine .app (.paren (.lam (x := ⟨default, "x"⟩) ?_ rfl rfl .bool)) .nil
  simp [distinct, simple]

theorem hidden_lowers (w : World) (a : Ty 0) :
    Lowers w (.mk [] [] []) [] [] Fin.elim0 hidden .bool (instanceAt w a).erase :=
  (hidden_resolves w).lowers (instanceAt w a).erase_typed rfl

theorem instances_differ (w : World) : (instanceAt w .bool).erase ≠ (instanceAt w .nat).erase := by
  intro h
  cases (Linked.lam.inj (Linked.app.inj h).1).1

theorem hidden_rejected (w : World) : Inference.check (n := 0) Fin.elim0 (implicitTree w) .bool = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro t h
  exact instances_differ w (congrArg Term.erase ((Inference.check_eq_some_iff t).mp h |>.2 _ _ rfl rfl))

end Silmaril.Logic.Lem.Elaboration.Resolution
