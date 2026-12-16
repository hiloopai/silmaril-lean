module

public import Silmaril.Proofs.SSA.FiniteExchange.Compact

/-! Support and composition of two result-preserving orders. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {D : Finset 𝔸} {c : Tree S.R X} {d : Tree S.R Y} {f : X → Y → Z}
  {a b : S.Act} {u : S.R a → Tree S.R X} {w : W}

def Equi (𝔸 : Type) [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] (f : X → Y → Z) :=
  ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem order_smul (h : Equi 𝔸 f) (π : FinPerm 𝔸) (c : Tree S.R X) (d : Tree S.R Y) :
    π • order c d f = order (π • c) (π • d) f := by
  simp only [order, Tree.smul_bind, Tree.smul_ret, h π, smul_inv_smul]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem support (h : Equi 𝔸 f) (p : Supports (↑D : Set 𝔸) c) (q : Supports (↑D : Set 𝔸) d) :
    Supports (↑D : Set 𝔸) (order c d f) :=
  fun π i => by rw [order_smul h, p π i, q π i]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem node_support (p : Supports (↑D : Set 𝔸) a) (q : FunSupports (↑D : Set 𝔸) u) :
    Supports (↑D : Set 𝔸) (Tree.node a u) := by
  rw [Tree.node_eq_bind]
  simpa only [Set.union_self] using Tree.supports_bind (Tree.supports_op p) q

theorem Proofs.square_follow (e : M.Equivariant) (i : M.NoInvent) (j : Square M a b w)
    {k : S.R a × S.R b → Tree S.R Z} (h : FunSupports (↑D : Set 𝔸) k) :
    M.out (Tree.node a (fun x => Tree.node b (fun y => k (x, y)))) w =
      M.out (Tree.node b (fun y => Tree.node a (fun x => k (x, y)))) w := by
  have t := out_bind_congr e i (supports_two (fun _ _ _ => rfl)) (supports_two (fun _ _ _ => rfl)) h j
  simpa only [two_bind, ← Tree.node_eq_bind] using t

theorem bottom_node (e : M.Equivariant) (p : ∃ O, M.step a w = some O ∧ O.Nonempty) :
    M.out (Tree.node a (fun _ => (⊥ : Tree S.R X))) w = M.out (⊥ : Tree S.R X) w := by
  obtain ⟨O, j, o, l⟩ := p
  have t := (M.exitsTo_op_iff).mpr ⟨O, j, l⟩
  have u := Tree.supports_op (supp_supports (𝔸 := 𝔸) a)
  obtain ⟨B, x, v, _, k, _⟩ := (exit_node e u o).mp t
  have s : Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (Tree.node a (fun _ => (⊥ : Tree S.R X))) :=
    node_support (supp_supports a) (fun π _ _ => Tree.smul_bot π)
  rw [out_eq_iff, fault_node e s]
  refine ⟨by simp [j, M.not_faults_bot], fun _ => ⟨fun o => ?_, ?_⟩⟩
  · rw [exit_node e s]; exact ⟨fun ⟨_, _, _, _, _, i, _⟩ => (no_exit i).elim, fun i => (no_exit i).elim⟩
  · exact ⟨fun _ => M.diverges_bot, fun _ => M.diverges_bot.step (k.step s)⟩

@[simp] theorem order_node (a : S.Act) (u : S.R a → Tree S.R X) (d : Tree S.R Y) (f : X → Y → Z) :
    order (Tree.node a u) d f = Tree.node a (fun x => order (u x) d f) := Tree.bind_node ..

@[simp] theorem order_bot (d : Tree S.R Y) (f : X → Y → Z) :
    order ⊥ d f = ⊥ := Tree.bot_bind ..

theorem order_ret (x : X) (d : Tree S.R Y) (f : X → Y → Z) :
    order (Tree.ret x) d f = order d (Tree.ret x) (fun y x => f x y) := by
  simp only [order, Tree.ret_bind]

end SSA.FiniteExchange
