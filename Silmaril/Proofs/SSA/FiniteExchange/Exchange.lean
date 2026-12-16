module

public import Silmaril.Proofs.SSA.FiniteExchange.Combine

/-! Two adjacent primitive heads suffice at each finite depth. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {R : Tree S.R X → Tree S.R Y → W → Prop}
  {a b : S.Act} {u : S.R a → Tree S.R X} {v : S.R b → Tree S.R Y} {w : W}
  {c : Tree S.R X} {d : Tree S.R Y} {f : X → Y → Z} {n : ℕ} {D : Finset 𝔸}

private abbrev flip (f : X → Y → Z) := fun y x => f x y

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem flipped (h : Equi 𝔸 f) : Equi 𝔸 (flip f) := fun π y x => h π x y

private def AtDepth (M : Machine 𝔸 S W) (R : Tree S.R X → Tree S.R Y → W → Prop)
    (f : X → Y → Z) (n : ℕ) :=
  ∀ c d w, R c d w → M.out (cut n (order c d f)) w = M.out (cut n (order d c (flip f))) w

private theorem head (e : M.Equivariant) (h : Equi 𝔸 f)
    (s : Supports (↑D : Set 𝔸) (Tree.node a u)) (t : Supports (↑D : Set 𝔸) d)
    (p : ∀ B x v, Branch M a w D B x v →
      M.out (cut n (order (u x) d f)) v = M.out (cut n (order d (u x) (flip f))) v) :
    M.out (cut (n + 1) (order (Tree.node a u) d f)) w =
      M.out (Tree.node a (fun x => cut n (order d (u x) (flip f)))) w := by
  have q := cut_support (support h s t) (n + 1)
  rw [order_node, cut_node] at q ⊢
  refine node_cong e q (node_support (Tree.supports_node_act s) ?_) p
  intro π j x
  rw [cut_smul, order_smul (flipped h), t π j, node_fun s π j]

private theorem left_head (e : M.Equivariant) (h : Equi 𝔸 f) (g : Guard M R)
    (p : R (Tree.node a u) d w) (ih : AtDepth M R f n) :
    M.out (cut (n + 1) (order (Tree.node a u) d f)) w =
      M.out (Tree.node a (fun x => cut n (order d (u x) (flip f)))) w := by
  obtain ⟨_, s, t, l, _⟩ := g.next _ _ _ p
  exact head e h s t fun _ _ _ j => ih _ _ _ (l _ _ _ (j.step s) j.choose_spec.2.2.2.2)

private theorem right_head (e : M.Equivariant) (h : Equi 𝔸 f) (g : Guard M R)
    (p : R c (Tree.node b v) w) (ih : AtDepth M R f n) :
    M.out (cut (n + 1) (order (Tree.node b v) c (flip f))) w =
      M.out (Tree.node b (fun y => cut n (order c (v y) f))) w := by
  obtain ⟨_, s, t, _, r⟩ := g.next _ _ _ p
  exact head e (flipped h) t s fun _ _ _ j => (ih _ _ _ (r _ _ _ (j.step t) j.choose_spec.2.2.2.2)).symm

private theorem both_heads (e : M.Equivariant) (i : M.NoInvent) (h : Equi 𝔸 f) (g : Guard M R)
    (p : R (Tree.node a u) (Tree.node b v) w) (ih : AtDepth M R f n) (ik : AtDepth M R f (n + 1)) :
    M.out (cut (n + 2) (order (Tree.node a u) (Tree.node b v) f)) w =
      M.out (cut (n + 2) (order (Tree.node b v) (Tree.node a u) (flip f))) w := by
  obtain ⟨D, s, t, l, _⟩ := g.next _ _ _ p
  let k := fun z : S.R a × S.R b => cut n (order (u z.1) (v z.2) f)
  have sk : FunSupports (↑D : Set 𝔸) k := by
    intro π j ⟨x, y⟩
    change π • cut n (order (u x) (v y) f) = cut n (order (u (π • x)) (v (π • y)) f)
    rw [cut_smul, order_smul h, node_fun s π j, node_fun t π j]
  rw [right_head e h g p ik]
  simp only [order_node, cut_node]
  refine Eq.trans ?_ (Proofs.square_follow e i (g.square _ _ _ _ _ p) sk)
  have q := cut_support (support h s t) (n + 2)
  rw [order_node, cut_node] at q
  have z := Tree.supports_bind (supports_two (a := a) (b := b) (f := Prod.mk) (𝔸 := 𝔸)
    (fun _ _ _ => rfl)) sk
  rw [two_bind] at z
  simp only [← Tree.node_eq_bind] at z
  let U := supp (𝔸 := 𝔸) a ∪ supp b ∪ D
  have aU : D ⊆ U := Finset.subset_union_right
  apply node_cong e (q.mono (Finset.coe_subset.mpr aU)) (by simpa only [U, Finset.coe_union] using z)
  intro B x v j
  have m := l _ _ _ (j.step (s.mono (Finset.coe_subset.mpr aU))) (j.choose_spec.2.2.2.2.mono_right aU)
  exact (ik _ _ _ m).trans (right_head e h g m ih)

theorem cut_exchange (e : M.Equivariant) (i : M.NoInvent) (h : Equi 𝔸 f) (g : Guard M R)
    (n : ℕ) (p : R c d w) :
    M.out (cut n (order c d f)) w = M.out (cut n (order d c (flip f))) w := by
  suffices ∀ n, AtDepth M R f n from this n _ _ _ p
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c d w p
    cases n with
    | zero => rfl
    | succ n =>
      have k := ih n (by omega)
      rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, u, rfl⟩
      · rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨b, v, rfl⟩
        · simp only [order_bot]
        · rw [order_ret]
        · rw [right_head e h g p k]
          simp only [order_bot, cut_bot, bottom_node e (g.right _ _ _ _ p)]
      · rw [order_ret]
      · rcases Tree.cases d with rfl | ⟨y, rfl⟩ | ⟨b, v, rfl⟩
        · rw [left_head e h g p k]
          simp only [order_bot, cut_bot, bottom_node e (g.left _ _ _ _ p)]
        · rw [order_ret]
        · cases n with
          | zero =>
            simp only [order_node, cut_node, cut_zero, bottom_node e (g.left _ _ _ _ p),
              bottom_node e (g.right _ _ _ _ p)]
          | succ n => exact both_heads e i h g p (ih n (by omega)) k

end SSA.FiniteExchange
