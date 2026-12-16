module

public import Silmaril.Proofs.SSA.FiniteExchange.Bounds

/-! Derive the interleaving invariant from separate primitive obligations. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
open scoped Pointwise
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {D U V : Finset 𝔸} {c : Tree S.R X} {d : Tree S.R Y} {k : X × Y → Tree S.R Z}
  {w : W} {P Q : Set W} {T : Set (X × W)} {H : Set (Y × W)}

theorem Separated.guard (h : Separated M c d P Q) :
    ∃ R, Guard M R ∧ ∀ p ∈ P, ∀ q ∈ Q, ∀ s g w, Join p q s → Join s g w → R c d w := by
  obtain ⟨_, _, A, B, l, r, i, j, z⟩ := h
  let R := fun c d w => ∃ p q s g, A c p ∧ B d q ∧ Join p q s ∧ Join s g w
  refine ⟨R, ⟨?_, ?_, ?_, ?_⟩, fun _ a _ b _ _ _ u v => ⟨_, _, _, _, i _ a, j _ b, u, v⟩⟩
  · rintro c d w ⟨p, q, s, g, a, b, u, v⟩
    obtain ⟨_, fq, x⟩ := join_assoc u v
    obtain ⟨_, fp, y⟩ := join_assoc (join_comm u) v
    obtain ⟨D, hD, n⟩ := l.next _ _ _ _ a x
    obtain ⟨U, hU, m⟩ := r.next _ _ _ _ b y
    refine ⟨D ∪ U, hD.mono (Finset.coe_subset.mpr Finset.subset_union_left),
      hU.mono (Finset.coe_subset.mpr Finset.subset_union_right), ?_, ?_⟩
    · intro _ _ _ h t
      obtain ⟨_, k, a'⟩ := n _ _ _ h (t.mono_right Finset.subset_union_left)
      obtain ⟨_, u', v'⟩ := join_assoc' k fq
      exact ⟨_, _, _, _, a', b, u', v'⟩
    · intro _ _ _ h t
      obtain ⟨_, k, b'⟩ := m _ _ _ h (t.mono_right Finset.subset_union_right)
      obtain ⟨_, u', v'⟩ := join_assoc' k fp
      exact ⟨_, _, _, _, a, b', join_comm u', v'⟩
  · rintro _ _ _ _ ⟨_, _, _, _, a, _, u, v⟩
    obtain ⟨_, _, x⟩ := join_assoc u v
    exact l.live _ _ _ _ _ a x
  · rintro _ _ _ _ ⟨_, _, _, _, _, b, u, v⟩
    obtain ⟨_, _, y⟩ := join_assoc (join_comm u) v
    exact r.live _ _ _ _ _ b y
  · rintro _ _ _ _ _ ⟨_, _, _, _, a, b, u, v⟩
    exact z _ _ _ _ _ _ _ (l.head _ _ _ a) (r.head _ _ _ b) u v

theorem Proofs.agree (e : M.Equivariant) (i : M.NoInvent) (h : Separated M c d P Q)
    (s : Supports (↑U : Set 𝔸) T) (t : Supports (↑V : Set 𝔸) H)
    (l : M.Triple c P T) (r : M.Triple d Q H)
    (b : (M.TripleTotal c P T ∧ M.TripleTotal d Q H) ∨ (FiniteOn M c P ∧ FiniteOn M d Q))
    (z : FunSupports (↑D : Set 𝔸) k) :
    M.Agree (c.bind fun x => d.bind fun y => k (x, y))
      (d.bind fun y => c.bind fun x => k (x, y)) (SepAlg.star P Q) := by
  rintro u ⟨p, q, m, n, a⟩ g w j
  obtain ⟨_, G, y⟩ := h.guard
  have v := y _ m _ n _ _ _ a j
  obtain ⟨_, f, f', _⟩ := G.next _ _ _ v
  apply Proofs.exchange e i G v _ z
  rcases b with ⟨l', r'⟩ | ⟨l', r'⟩
  · exact .inl ⟨total_order e f f' s l' r' m n a j, total_order e f' f t r' l' n m (join_comm a) j⟩
  · exact .inr ⟨finite_order e f f' s l l' r' m n a j, finite_order e f' f t r r' l' n m (join_comm a) j⟩

theorem Proofs.cover_of_triples {pre : S.Act → W → Prop} {A : Tree S.R X → W → Prop}
    (fs : ∀ c p, A c p → ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c)
    (heads : ∀ a f p, A (Tree.node a f) p → pre a p ∧
      ∃ (T : Set (S.R a × W)) (D : Finset 𝔸), Supports (↑D : Set 𝔸) T ∧
        M.TripleTotal (Tree.op a) {p} T ∧ ∀ x q, (x, q) ∈ T → A (f x) q) :
    Cover M pre A := by
  refine ⟨fun a f p j => (heads a f p j).1, ?_, ?_⟩
  · intro a f p g w j t
    obtain ⟨_, _, _, _, k, _⟩ := heads a f p j
    cases r : M.step a w with
    | none => exact ((k.1 p rfl _ _ t).1 (faults_op_iff.mpr r)).elim
    | some O =>
      refine ⟨O, rfl, Set.nonempty_iff_ne_empty.mpr fun h => ?_⟩
      exact (k.2 p rfl _ _ t).2 (blocked_op_iff.mpr (h ▸ r))
  · intro c p g w j t
    obtain ⟨D, d⟩ := fs _ _ j
    by_cases n : ∃ a f, c = Tree.node a f
    · obtain ⟨a, f, rfl⟩ := n
      obtain ⟨_, T, U, s, k, h⟩ := heads _ _ _ j
      refine ⟨D ∪ (supp a ∪ (supp g ∪ U)), d.mono (Finset.coe_subset.mpr Finset.subset_union_left), ?_⟩
      intro B u v i z
      obtain ⟨x, ⟨O, b, y, o, l, _⟩, rfl⟩ := invert i z
      have az := z.mono_right Finset.subset_union_right
      have ex := exits_op_iff.mpr ⟨O, b, y, o, az.mono_right Finset.subset_union_left, l⟩
      obtain ⟨q, r, m⟩ := k.1.exits s (show p ∈ ({p} : Set W) from rfl) t ex
        (az.mono_right Finset.subset_union_right)
      exact ⟨q, r, h _ _ m⟩
    · refine ⟨D, d, ?_⟩
      rintro _ _ _ ⟨a, f, _, _, r, _⟩ _
      exact (n ⟨a, f, r⟩).elim

end SSA.FiniteExchange
