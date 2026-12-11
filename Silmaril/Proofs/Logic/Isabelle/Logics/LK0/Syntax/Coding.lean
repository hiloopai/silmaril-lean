module

public import Silmaril.Logic.Isabelle.Logics.LK0.Syntax.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0

open Silmaril.Logic.Isabelle.Logics.LK0

theorem expr_injective {t k} : Function.Injective (@Expr.number t k) := by
  intro a b h
  induction a <;> cases b <;>
    simp only [Expr.number, Nat.pair_eq_pair, true_and] at h
  case app.app | rel.rel =>
    obtain ⟨rfl, rfl, he⟩ := h
    have he' := List.ofFn_inj.mp (Encodable.encode_injective he)
    congr 1
    funext i
    have hi := congrFun he' i
    grind
  all_goals grind

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0
