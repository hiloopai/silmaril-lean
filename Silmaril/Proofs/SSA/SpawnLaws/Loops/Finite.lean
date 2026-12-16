module

public import Silmaril.SSA.SpawnLaws.Loops.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {c : X → Tree S.R (Z ⊕ X)} {d : Y → Tree S.R (Z ⊕ Y)} {f : X → Tree S.R Y}
  {I : Set (X × W)} {J : Set (Y × W)} {Q : Set (Z × W)} {D : Finset 𝔸}
  (E : M.Equivariant) (N : M.NoInvent)

omit [Infinite 𝔸] in
theorem resume_sup {k : X → Tree S.R Z} (sk : FunSupports (↑D : Set 𝔸) k) :
    FunSupports (↑D : Set 𝔸) (Sum.elim Tree.ret k) := by
  intro π hp q
  cases q with
  | inl z => exact Tree.smul_ret π z
  | inr x => exact sk π hp x

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem bind_sup {k : Y → Tree S.R Z} (sf : FunSupports (↑D : Set 𝔸) f)
    (sk : FunSupports (↑D : Set 𝔸) k) : FunSupports (↑D : Set 𝔸) (fun x => (f x).bind k) :=
  Set.union_self (↑D : Set 𝔸) ▸ sf.bind sk

omit [Infinite 𝔸] in
theorem unroll_sup (sc : FunSupports (↑D : Set 𝔸) c) (n : ℕ) :
    FunSupports (↑D : Set 𝔸) (unroll c n) := by
  induction n with
  | zero => exact fun π _ _ => Tree.smul_bot π
  | succ _ ih => exact bind_sup sc (resume_sup ih)

include E N in
theorem split_exit {b : Tree S.R X} {k : X → Tree S.R Y} {B : Finset 𝔸}
    (sb : Supports (↑B : Set 𝔸) b) (sk : FunSupports (↑D : Set 𝔸) k) {w : W}
    {o : Res 𝔸 (Y × W)} :
    M.ExitsTo (b.bind k) w o ↔ ∃ C x v r, M.Exits b w C x v ∧ Disjoint C D ∧
      M.ExitsTo (k x) v r ∧ o = Res.nu C r := by
  constructor
  · rintro ⟨_, _, _, h, rfl⟩
    obtain ⟨C, x, v, A, y, v', h₁, h₂, dis, eq⟩ := h.of_bind E sb D
    exact ⟨C, x, v, Res.mk A (y, v'), h₁, dis.mono_left Finset.subset_union_left,
      ⟨_, _, _, h₂, rfl⟩, eq⟩
  · rintro ⟨C, x, v, _, h, dis, ex, rfl⟩
    exact ExitsTo.bind E N sk ⟨_, _, _, h, rfl⟩ dis ex

include E N in
theorem exits_unroll (sc : FunSupports (↑D : Set 𝔸) c) (x : X) (w : W) (o : Res 𝔸 (Z × W)) :
    M.ExitsTo (Tree.dagger c x) w o ↔ ∃ n, M.ExitsTo (unroll c n x) w o := by
  constructor
  · rintro ⟨B, z, v, ex, rfl⟩
    obtain ⟨B', z', v', path, eq⟩ := ex.rounds E sc (D := D ∪ supp x) Finset.Subset.rfl
    rw [eq]
    have aux : ∀ {b w B z v}, M.RExits c D b w B z v → ∀ x, b = c x →
        ∃ n, M.ExitsTo (unroll c n x) w (Res.mk B (z, v)) := by
      intro b w B z v r
      induction r with
      | done ex dis =>
        rintro x rfl
        refine ⟨1, (split_exit E N (sc.apply x) (resume_sup (unroll_sup sc 0))).mpr
          ⟨_, _, _, _, ex, dis, ⟨_, _, _, .ret _ _, rfl⟩, ?_⟩⟩
        simp only [Res.nu_mk, Finset.union_empty]
      | next ex dis _ ih =>
        rintro x rfl
        obtain ⟨n, h⟩ := ih _ rfl
        exact ⟨n + 1, (split_exit E N (sc.apply x) (resume_sup (unroll_sup sc n))).mpr
          ⟨_, _, _, _, ex, dis, h, rfl⟩⟩
    exact aux (path.mono Finset.subset_union_left) _ rfl
  · rintro ⟨n, h⟩
    induction n generalizing x w o with
    | zero =>
      obtain ⟨_, _, _, ex, _⟩ := h
      exact (M.not_exits_bot ex).elim
    | succ n ih =>
      obtain ⟨B, z, v, r, ex, dis, tail, rfl⟩ :=
        (split_exit E N (sc.apply x) (resume_sup (unroll_sup sc n))).mp h
      rw [Tree.dagger_fix]
      refine (split_exit E N (sc.apply x) sc.resume).mpr ⟨_, _, _, _, ex, dis, ?_, rfl⟩
      cases z with
      | inl _ => exact tail
      | inr y => exact ih y v r tail

end Silmaril.SSA.SpawnLaws.Proofs
