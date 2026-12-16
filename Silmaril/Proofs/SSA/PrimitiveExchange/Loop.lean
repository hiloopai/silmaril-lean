module

public import Silmaril.SSA.PrimitiveExchange.Loop.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Model
import Silmaril.Proofs.SSA.PrimitiveExchange.Swap

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg
open scoped Pointwise

abbrev arg := PUnit.unit
abbrev action (c : Cmd) := inst (.cmd c) arg

theorem loop_unfold :
    loop.den arg = Tree.bind (Tree.op (action .tick))
      (Sum.elim Tree.ret fun _ => loop.den arg) := by
  have body (a : PUnit) : round.den arg a = Tree.op (action .tick) := by
    change Tree.bind (model.act (Op.cmd .tick) arg) _ = _
    conv_rhs => rw [← Tree.bind_ret (Tree.op (action .tick))]
    congr 1
    funext x
    rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp only [RTm.den, Model.val, Model.var] <;> rfl
  have dl : loop.den arg = Tree.dagger (round.den arg) arg := by
    change Tree.bind (Tree.dagger (round.den arg) arg) Tree.ret = _
    rw [Tree.bind_ret]
  rw [dl]
  conv_lhs => rw [Tree.dagger_fix, body]
  congr 2

theorem commit_den : commit.den arg = Tree.bind (Tree.op (action .seal)) (fun _ => Tree.ret arg) := by
  rfl

private theorem den_order (p q : Prefix) :
    (RTm.slet (.lam (.slet (.lam done) q.wk)) p).den arg =
      Tree.bind (p.den arg) (fun _ => q.den arg) := by
  change Tree.bind (p.den arg) (fun x => Tree.bind ((q.wk (A := .unit)).den (arg, x))
    (fun y => done.den ((arg, x), y))) = _
  congr 1
  funext x
  rw [RTm.den_wk]
  exact Tree.bind_ret _

theorem before_den : before.den arg = Tree.bind (loop.den arg) (fun _ => commit.den arg) :=
  den_order loop commit

theorem after_den : after.den arg = Tree.bind (Tree.op (action .seal)) (fun _ => loop.den arg) := by
  have h : done.ren Ren.swap = done := by simp [done, RTm.ren, Tm.ren]
  rw [after, h, den_order, commit_den, Tree.bind_assoc, Tree.ret_bind]

private theorem equiv : model.M.Equivariant := Machine.withGhost_equivariant equivariant

private theorem runs {c : Cmd} {w v : State} {B : Finset ℕ} {x : Bit}
    (h : model.M.Exits (Tree.op (action c)) w B x v) : edge c x w.balance v.balance := by
  have ho := (Machine.outIs_op (M := model.M) (a := action c) (w := w) (O := outcomes c w) rfl).2.2
  exact command_rep ((ho _).1 ⟨_, _, _, h, rfl⟩)

theorem loop_infinite (w : State) (hw : w.balance ≤ 0) : model.M.Diverges (loop.den arg) w := by
  refine ⟨fun t u => t = loop.den arg ∧ u = w, ⟨rfl, rfl⟩, ?_⟩
  rintro t u ⟨rfl, rfl⟩
  refine Or.inr ⟨∅, loop.den arg, u, ?_, rfl, rfl⟩
  refine ⟨action .tick, Sum.elim Tree.ret (fun _ => loop.den arg), outcomes .tick u, again,
    loop_unfold.trans (Tree.node_eq_bind _ _).symm, rfl, ⟨again, u.balance, Or.inl ⟨hw,rfl⟩, rfl⟩,
    Finset.empty_subset _, ⟨_, loop.supports_den arg, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩

theorem loop_finite (w : State) (hw : 0 < w.balance) : ¬ model.M.Diverges (loop.den arg) w := by
  intro h
  rw [loop_unfold] at h
  rcases h.of_bind equiv (Tree.supports_op (supp_supports _)) ∅ with hd | ⟨B,x,v,he,_,hd⟩
  · exact Machine.not_diverges_op hd
  have hx := runs he
  cases x with
  | inl => exact Machine.not_diverges_ret _ hd
  | inr =>
    change (w.balance ≤ 0 ∧ _) ∨ (1 < w.balance ∧ v.balance = w.balance - 1) at hx
    exact loop_finite v (by omega) hd
termination_by w.balance.toNat
decreasing_by omega

theorem before_infinite : model.M.Diverges (before.den arg) ⟨0⟩ := by
  rw [before_den]
  exact (loop_infinite ⟨0⟩ (by decide)).bind_left equiv (fun π hπ _ => commit.supports_den arg π hπ)

theorem after_finite (w : State) : ¬ model.M.Diverges (after.den arg) w := by
  rw [after_den]
  intro h
  rcases h.of_bind equiv (Tree.supports_op (supp_supports _)) ∅ with hd | ⟨B,x,v,he,_,hd⟩
  · exact Machine.not_diverges_op hd
  have hx := runs he
  cases x with
  | inl =>
    change (_ ∧ 0 < v.balance) ∨ (0 < w.balance ∧ v.balance = w.balance) at hx
    exact loop_finite v (by omega) hd
  | inr => exact hx

theorem not_framed : ¬ LocalOutcomes.Framed model.M (loop.den arg) ⟨0⟩ := by
  intro h
  have local0 := (LocalOutcomes.localAt_iff_framed w1).2 h
  exact loop_finite ⟨1⟩ (by decide) (local0.div (join_emp _) (k := ⟨1⟩) rfl
    (loop_infinite ⟨0⟩ (by decide)))

end SSA.PrimitiveExchange.Proofs
