module

public import Silmaril.SSA.StageReader.Progress.Defs
public import Silmaril.SSA.StageReader.Batch.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q} {D G : Finset 𝔸} {p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {a : A} {T : Tbl 𝔸 W Fml} {π : FinPerm 𝔸} {m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

namespace Proofs

theorem Next.external
    (entry : Next M sem E own J₀ J' sd G c b τ D T t a p tk o π s m)
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (forward : BatchProgress M sem E own J₀ J' sd G c b τ D t s) : (sys M sem E).Inf s := by
  let V := sys M sem E
  -- Include the finite tail from the last exhibited mark to the next boundary.
  let I := fun u => V.Inf u ∨ ∃ v K T a p tk q π m,
    V.Reach u v ∧ V.Reach s v ∧ D ⊆ K ∧ Supports (↑K : Set 𝔸) a ∧
    (a, p) ∈ Machine.namesPost J₀ K ∧ Next M sem E own J₀ J' sd G c b τ K T t a p tk q π v m
  refine ⟨I, .inr ⟨s, D, T, a, p, tk, o, π, m, .refl _, .refl _, subset_rfl, ha, mem, entry⟩, ?_⟩
  intro u h
  rcases h with run | ⟨v, K, T, a, p, tk, q, π, m, tail, reached, sub, sup, mem, next⟩
  · obtain ⟨x, y, path, mark, inf⟩ := run.unfold
    exact ⟨x, y, path, mark, .inl inf⟩
  obtain ⟨n, pos, gated⟩ := forward K T a p tk q π v m sub reached sup mem next
  have sdK := sdG.trans next.stage.gD
  have image : Supports (↑K : Set 𝔸) (τ a) := fun π hπ =>
    (unif.hτs π (fun i hi => hπ i (sdK hi)) a).trans (congrArg τ (sup π hπ))
  rcases stage_rounds unif sdG hJ back image (unif.hτJ _ _ _ mem) next.joined pos next.ready gated with
    run | ⟨x, y, w, path, mark, rest, L, T', _, p', tk', o', π', m', kl, _, _, all⟩
  · obtain ⟨x, y, path, mark, inf⟩ := run.unfold
    exact ⟨x, y, tail.trans path, mark, .inl inf⟩
  obtain ⟨a', j, _, ha', _, mem', next'⟩ := all ∅
  have toNext := ((reached.trans path).tail (.inr ⟨true, mark⟩)).trans rest
  exact ⟨x, y, tail.trans path, mark, .inr ⟨w, L ∪ j, T', a', p', tk', o', π', m',
    rest, toNext, (sub.trans kl).trans Finset.subset_union_left, ha', mem', next'⟩⟩

end Proofs
end SSA.Pool.StageReader
