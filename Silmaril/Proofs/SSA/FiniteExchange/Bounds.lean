module

public import Silmaril.Proofs.SSA.FiniteExchange.Limit

/-! Composition of framed termination or nominal finite branching. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
open scoped Pointwise
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {D U : Finset 𝔸} {c : Tree S.R X} {d : Tree S.R Y} {k : X → Tree S.R Y}
  {w : W} {P Q : Set W} {T : Set (X × W)} {f : X → Y → Z}

private def large (M : Machine 𝔸 S W) (a : S.Act) (w : W) :=
  ∃ O, M.step a w = some O ∧ ¬ O.Finite

private theorem large_smul (e : M.Equivariant) (π : FinPerm 𝔸) (a : S.Act) (w : W)
    (h : large M a w) : large M (π • a) (π • w) := by
  obtain ⟨O, j, l⟩ := h
  refine ⟨(π • ·) '' O, by rw [e π a w, j]; rfl, ?_⟩
  exact fun t => l (Set.Finite.of_finite_image t (MulAction.injective π).injOn)

private theorem finite_iff : FiniteAt M c w ↔ ¬ M.Halts (large M) c w := by
  constructor
  · rintro h ⟨_, _, _, _, j, rfl, O, i, k⟩; exact k (h _ _ _ _ j i)
  · intro h a f v O j i
    by_contra l
    exact h ⟨_, _, _, _, j, rfl, O, i, l⟩

theorem finite_ret (x : X) : FiniteAt M (Tree.ret x) w := by
  intro a f v O j
  generalize i : Tree.ret x = c at j
  cases j with
  | refl => exact (Tree.ret_ne_node _ _ _ i).elim
  | step s _ => obtain ⟨_, _, _, _, r, _⟩ := s; exact (Tree.ret_ne_node _ _ _ (i.trans r)).elim

theorem finite_bind (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c) (j : FiniteAt M c w)
    (l : ∀ B x v, M.Exits c w B x v → Disjoint B U → FiniteAt M (k x) v) :
    FiniteAt M (c.bind k) w := by
  refine finite_iff.mpr fun i => ?_
  rcases i.of_bind e (large_smul e) s U with h | ⟨B, x, v, h, t, u⟩
  · exact finite_iff.mp j h
  · exact finite_iff.mp (l _ _ _ h t) u

private theorem after_first (s : Supports (↑U : Set 𝔸) T) (j : M.Triple c P T)
    {p q t g : W} (i : p ∈ P) (a : Join p q t) (b : Join t g w) :
    ∃ D : Finset 𝔸, ∀ B x v, M.Exits c w B x v → Disjoint B D → ∃ r, Join q r v := by
  obtain ⟨m, l, n⟩ := join_assoc a b
  refine ⟨supp m ∪ U, fun _ _ _ h k => ?_⟩
  obtain ⟨p', r, _⟩ := j.exits s i n h k
  obtain ⟨_, _, u⟩ := join_assoc l (join_comm r)
  exact ⟨_, u⟩

theorem finite_order (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c) (t : Supports (↑D : Set 𝔸) d)
    (l : Supports (↑U : Set 𝔸) T) (j : M.Triple c P T) (m : FiniteOn M c P) (n : FiniteOn M d Q)
    {p q u g : W} (i : p ∈ P) (k : q ∈ Q) (a : Join p q u) (b : Join u g w) :
    FiniteAt M (order c d f) w := by
  obtain ⟨_, _, h⟩ := join_assoc a b
  obtain ⟨V, r⟩ := after_first l j i a b
  apply finite_bind (U := V) e s (m _ i _ _ h)
  intro B x v y z
  obtain ⟨_, o⟩ := r _ _ _ y z
  exact finite_bind (U := ∅) e t (n _ k _ _ o) fun _ _ _ _ _ => finite_ret _

theorem total_order (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c) (t : Supports (↑D : Set 𝔸) d)
    (l : Supports (↑U : Set 𝔸) T) {T' : Set (Y × W)} (m : M.TripleTotal c P T) (n : M.TripleTotal d Q T')
    {p q u g : W} (i : p ∈ P) (k : q ∈ Q) (a : Join p q u) (b : Join u g w) :
    ¬ M.Diverges (order c d f) w := by
  obtain ⟨_, _, h⟩ := join_assoc a b
  obtain ⟨V, r⟩ := after_first l m.1 i a b
  intro j
  rcases j.of_bind e s V with y | ⟨B, x, v, y, z, dd⟩
  · exact (m.2 _ i _ _ h).1 y
  obtain ⟨_, o⟩ := r _ _ _ y z
  rcases dd.of_bind e t ∅ with y | ⟨_, _, _, _, _, y⟩
  · exact (n.2 _ k _ _ o).1 y
  · exact M.not_diverges_ret y

end SSA.FiniteExchange
