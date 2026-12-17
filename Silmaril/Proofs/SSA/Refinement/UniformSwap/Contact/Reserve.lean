module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Replay
public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms

/-!
# Keep probes fresh along one marked path

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

namespace Proofs

variable {D H R : Finset A} {π : FinPerm A} {σ : Cfg A S W F X} {q : E.Q}

-- Krishnaswami's more_sim moves fresh creations away from R. Here
-- we keep the entire mapped reservation off R, including learned names.
private theorem extend {B N : Finset A} {z : Part A W F}
    (sub : H ⊆ D) (k : Known E D σ q) (fix : ∀ i ∈ H, π i = i)
    (apart : Disjoint (D.map π.toEmbedding) R) (fresh : Disjoint B (D ∪ supp z.1)) :
    ∃ ρ : FinPerm A, (∀ i ∈ H, ρ i = i) ∧ ρ • σ = π • σ ∧ ρ • q = π • q ∧
      D.map ρ.toEmbedding = D.map π.toEmbedding ∧
      Disjoint ((D ∪ N ∪ supp z.1).map ρ.toEmbedding) R ∧
      Disjoint (B.map ρ.toEmbedding) (D.map π.toEmbedding ∪ R ∪ supp (ρ • z).1) := by
  let V := D ∪ N ∪ supp z.1 ∪ B
  let P := D.map π.toEmbedding
  let L := V.map π.toEmbedding \ P
  obtain ⟨ν, hold, disj⟩ := exists_fresh_perm L P R Finset.sdiff_disjoint
  let ρ := ν * π
  have eqD : D.map ρ.toEmbedding = P := by
    rw [map_mul_perm, FinPerm.map_eq_of_fixes hold]
  have avoid : Disjoint (V.map ρ.toEmbedding) R := by
    rw [map_mul_perm]
    apply Finset.disjoint_left.mpr
    rintro i hi hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    change ν j ∈ R at hr
    by_cases old : j ∈ P
    · rw [hold j old] at hr
      exact Finset.disjoint_left.mp apart old hr
    · exact Finset.disjoint_left.mp disj (Finset.mem_map.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj, old⟩, rfl⟩) hr
  rw [show V = D ∪ N ∪ supp z.1 ∪ B from rfl, Finset.map_union, Finset.disjoint_union_left] at avoid
  have orig := (Finset.disjoint_map ρ.toEmbedding).mpr fresh
  rw [Finset.map_union, eqD, map_supp, Finset.disjoint_union_right] at orig
  refine ⟨ρ, ?_, mul_smul_of_fixes_map k.pool hold, mul_smul_of_fixes_map k.state hold, eqD, avoid.1,
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨orig.1, avoid.2⟩, orig.2⟩⟩
  intro i hi
  rw [FinPerm.mul_apply, hold (π i) (Finset.mem_map.mpr ⟨i, sub hi, rfl⟩), fix i hi]

omit [Infinite A] in
private theorem unaffected {Z : Type u} [MulAction (FinPerm A) Z] {x : Z} {i j : A}
    (hx : Supports (↑(D.erase i) : Set A) x) (hi : π i = i) (hj : j ∉ D.map π.toEmbedding) :
    FinPerm.swap i j • (π • x) = π • x := by
  apply hx.smul π
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp ha
  exact FinPerm.swap_apply_of_ne_of_ne (fun e => ne (π.injective (e.trans hi.symm)))
    (fun e => hj (Finset.mem_map.mpr ⟨a, mem, e⟩))

private def Aligned (H R : Finset A) (I : Set A) (K : Set (FinPerm A)) : Prop :=
  ∀ μ ∈ K, ∃ i ∈ I, i ∈ H ∧ ∃ j ∈ R, μ = FinPerm.swap i j

private abbrev padded (R : Finset A) (π : FinPerm A) (u : State S E) : State S E :=
  (u.1.map π.toEmbedding ∪ R, π • u.2.1, π • u.2.2)

omit [Infinite A] in
private theorem aligned_next {u : State S E} {I : Set A} {K : Set (FinPerm A)}
    (fix : ∀ i ∈ H, π i = i) (apart : Disjoint (u.1.map π.toEmbedding) R)
    (h : Aligned H R I K) :
    Aligned H R (retained u I) {μ ∈ K | Shared μ (padded R π u)} := by
  rintro μ ⟨mem, pool, peer⟩
  obtain ⟨i, hi, a, j, b, rfl⟩ := h μ mem
  have off := Finset.disjoint_right.mp apart b
  exact ⟨i, ⟨hi, fun s => pool (unaffected s (fix i a) off),
    fun s => peer (unaffected s (fix i a) off)⟩, a, j, b, rfl⟩

private def Relay (H R : Finset A) (u : State S E × Set A) (v : State S E × Set (FinPerm A)) : Prop :=
  Aligned H R u.2 v.2 ∧ H ⊆ u.1.1 ∧ Known E u.1.1 u.1.2.1 u.1.2.2 ∧
  ∃ π : FinPerm A, (∀ i ∈ H, π i = i) ∧ Disjoint (u.1.1.map π.toEmbedding) R ∧ v.1 = padded R π u.1

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hw he hs in
private theorem relay (en : E.Named H) : Sys.Sim (watch M sem E) (masked M sem E) (Relay H R) where
  bot := by
    rintro ⟨u, I⟩ ⟨_, K⟩ ⟨_, _, _, π, fix, _, rfl⟩ h
    exact (sys_smul he hs en fix).bot u (stSmul π u) rfl h
  step := by
    rintro ⟨u, I⟩ ⟨_, K⟩ ⟨w, _⟩ ⟨al, sub, k, π, fix, apart, rfl⟩ ⟨e, rfl⟩
    have next := aligned_next fix apart al
    have kn := k.step hw e
    cases e with
    | @mk D σ σ' q t B N z fit s disj =>
      obtain ⟨ρ, fr, c, p, d, a, ok⟩ := extend (N := N) sub k fix apart disj
      refine ⟨(padded R ρ (D ∪ N ∪ supp z.1, σ', q), _), ⟨?_, rfl⟩, next,
        sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), kn, ρ, fr, a, rfl⟩
      have ff := fit.smul hs ρ
      have ss := s.smul he hs ρ
      rw [← en.part ρ fr, c, p] at ff ss
      dsimp only [Prod.fst, Prod.snd, padded]
      rw [more_names d, p]
      exact EStep.mk ff ss ok
  move := by
    rintro ⟨u, I⟩ ⟨_, K⟩ b ⟨w, _⟩ ⟨al, sub, k, π, fix, apart, rfl⟩ ⟨e, rfl⟩
    have next := aligned_next fix apart al
    cases e with
    | @mk D σ σ' q q' B N l z fit h mv fit' disj =>
      obtain ⟨move, guard⟩ := h
      have edge : (sys M sem E).move (D, σ, q) b (D ∪ N ∪ supp z.1, σ', q') :=
        EMove.mk fit move mv fit' disj
      obtain ⟨ρ, fr, c, p, d, a, ok⟩ := extend (N := N) sub k fix apart disj
      refine ⟨b, (padded R ρ (D ∪ N ∪ supp z.1, σ', q'), _), ⟨?_, rfl⟩, id, next,
        sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), k.move edge, ρ, fr, a, rfl⟩
      have ff := fit.smul hs ρ
      have f' := fit'.smul hs ρ
      have m := en.move ρ fr _ _ _ _ _ _ move
      have v := mv.smul hs ρ
      rw [← en.part ρ fr, c, p] at ff
      rw [p] at m
      rw [← en.part ρ fr, ← en.part ρ fr, c, p] at v
      rw [← en.part ρ fr] at f'
      dsimp only [Prod.fst, Prod.snd, padded]
      rw [more_names d]
      refine EMove.mk ff ⟨m, ?_⟩ v f' ok
      intro μ mem sh
      obtain ⟨i, hi, inH, j, inR, rfl⟩ := next μ ⟨mem, sh⟩
      have off := Finset.disjoint_right.mp a inR
      obtain ⟨label, part⟩ := guard i hi
      rw [en.part ρ fr]
      exact ⟨unaffected label (fr i inH) off, unaffected part (fr i inH) off⟩

include hw he hs in
theorem infs_reserved {G I : Finset A} (en : E.Named G) (k : Known E D σ q)
    (apart : Disjoint D R) (ps : List (FinPerm A))
    (swaps : ∀ π ∈ ps, ∃ i ∈ I, i ∈ D ∧ ∃ j ∈ R, π = FinPerm.swap i j)
    (comm : ∀ π ∈ ps, ∀ ρ ∈ ps, Commute π ρ) (fixed : ∀ π ∈ ps, ∀ i ∈ G, π i = i)
    (part : ∀ π ∈ ps, π • E.part q = E.part q)
    (yes : (watch M sem E).Inf ((D, σ, q), ↑I)) :
    Infs M sem E (D ∪ R) σ (ps.prod • q) := by
  have reserve : ∀ π ∈ ps, ∀ i ∉ D ∪ R, π i = i := by
    intro π hp i hi
    obtain ⟨a, _, ha, b, hb, rfl⟩ := swaps π hp
    exact FinPerm.swap_apply_of_ne_of_ne (fun eq => hi (eq ▸ Finset.mem_union_left _ ha))
      (fun eq => hi (eq ▸ Finset.mem_union_right _ hb))
  apply unmask en he hs ps comm fixed reserve part
  apply (relay hw he hs k.env (R := R)).inf _ yes
  have ident := FinPerm.map_eq_of_fixes (π := (1 : FinPerm A)) (B := D) (fun _ _ => rfl)
  exact ⟨swaps, Finset.Subset.refl D, k, 1, fun _ _ => rfl, by rwa [ident],
    by simp only [padded, one_smul, ident]⟩

end Proofs
end SSA.Pool.UniformSwap.Contact
