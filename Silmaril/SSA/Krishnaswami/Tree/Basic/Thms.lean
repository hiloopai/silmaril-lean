module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Part2.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Basic.Part3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder

variable {Act : Type u} (R : Act → Type u) {X Y Z : Type u}

namespace Tree

variable {R}

/-- A tree is `⊥`, a leaf `ret x`, or a node. -/
theorem cases (t : Tree R X) : t = ⊥ ∨ (∃ x, t = ret x) ∨ ∃ a κ, t = node a κ :=
  proof_cases t

theorem node_sub (a : Act) (κ : R a → Tree R X) (r : R a) : (node a κ).sub a r = κ r := by
  refine ext (funext fun p => ?_)
  simp [node, sub, Raw.child, Raw.node]

theorem node_inj {a : Act} {κ κ' : R a → Tree R X} (h : node a κ = node a κ') : κ = κ' := by
  funext r
  rw [← node_sub a κ r, h, node_sub]

theorem node_act_inj {a a' : Act} {κ : R a → Tree R X} {κ' : R a' → Tree R X}
    (h : node a κ = node a' κ') : a = a' := by
  have := congrFun (congrArg val h) []
  simp only [node, val_mk, Raw.node] at this
  exact Sum.inr.inj (Part.some_injective this)

theorem ret_ne_node (x : X) (a : Act) (κ : R a → Tree R X) : ret x ≠ node a κ :=
  proof_ret_ne_node x a κ

theorem bot_ne_node (a : Act) (κ : R a → Tree R X) : (⊥ : Tree R X) ≠ node a κ :=
  proof_bot_ne_node a κ

theorem bot_ne_ret (x : X) : (⊥ : Tree R X) ≠ ret x :=
  proof_bot_ne_ret x

theorem ret_inj {x y : X} (h : (ret x : Tree R X) = ret y) : x = y := by
  have := congrFun (congrArg val h) []
  simp only [ret, val_mk, Raw.ret] at this
  exact Sum.inl.inj (Part.some_injective this)

theorem ret_bind (x : X) (k : X → Tree R Y) : bind (ret x) k = k x :=
  ext (funext fun p => Raw.bind_ret_left x _ p)

theorem bind_ret (t : Tree R X) : bind t ret = t :=
  ext (funext fun p => Raw.bind_ret_right t.val_wf p)

theorem bind_assoc (t : Tree R X) (k : X → Tree R Y) (l : Y → Tree R Z) :
    bind (bind t k) l = bind t fun x => bind (k x) l :=
  ext (funext fun p => Raw.bind_assoc _ _ p t.val)

theorem bot_bind (k : X → Tree R Y) : bind (⊥ : Tree R X) k = ⊥ :=
  ext (funext fun p => Raw.bind_none _ p)

variable (R) in
/-- Trees are an ω-continuous monad. -/
noncomputable def contMonad : ContMonad.{u} where
  T := Tree R
  ret := ret
  bind := bind
  ret_bind := ret_bind
  bind_ret := bind_ret
  bind_assoc := bind_assoc
  bot_bind := bot_bind
  bind_cont_left k := by exact proof_bind_cont_left k
  bind_cont_right t := by exact proof_bind_cont_right t

variable (R) in
/-- (M1) Trees give an indexed Elgot Freyd category over the category of types: a computation
of type `A` in context `Δ` is a function `Δ → Tree R A`. -/
noncomputable def indexedElgotFreyd : IndexedElgotFreyd.{u} (Type u) :=
  (contMonad R).toIndexedElgotFreyd

end Tree

end SSA
