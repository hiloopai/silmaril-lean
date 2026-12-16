module

public import Silmaril.SSA.NativeEquations.Words.Defs

/-! # Reading action sequences and the return bit back from trees -/

public section

namespace SSA.NativeEquations.Words.Proofs

variable {F X Y : Type}

theorem trace_inj (x : X) {fs gs : List F} {s t : Bool}
    (h : trace x s fs = trace x t gs) : fs = gs ∧ s = t := by
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil =>
      cases s <;> cases t
      · exact ⟨rfl, rfl⟩
      · exact (Tree.bot_ne_ret _ h.symm).elim
      · exact (Tree.bot_ne_ret _ h).elim
      · exact ⟨rfl, rfl⟩
    | cons g gs =>
      cases s
      · exact (Tree.ret_ne_node _ _ _ h).elim
      · exact (Tree.bot_ne_node _ _ h).elim
  | cons f fs ih =>
    cases gs with
    | nil =>
      cases t
      · exact (Tree.ret_ne_node _ _ _ h.symm).elim
      · exact (Tree.bot_ne_node _ _ h.symm).elim
    | cons g gs =>
      have : f = g := Tree.node_act_inj h
      subst g
      obtain ⟨rfl, rfl⟩ := ih (congrFun (Tree.node_inj h) ())
      exact ⟨rfl, rfl⟩

theorem trace_bind (x : X) (y : Y) (fs : List F) (s : Bool) (k : X → Tree (Reply F) Y)
    (hk : k x = trace y s []) :
    Tree.bind (trace x false fs) k = trace y s fs := by
  induction fs with
  | nil => exact (Tree.ret_bind _ _).trans hk
  | cons f fs ih => simp only [trace, Tree.bind_node, ih]

end SSA.NativeEquations.Words.Proofs
