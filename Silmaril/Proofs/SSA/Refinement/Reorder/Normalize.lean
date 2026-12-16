module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawJoin.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Show

/-! Recover a dead state after finitely many unmatched steps. For Neel Krishnaswami’s SC pools. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Handles

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {D K : Finset 𝔸} {t a b : 𝔸} {Q : Fml}
  {p p₀ p' pq : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))

-- With a dead target, each possible source transition strictly decreases
-- the index. The target and its observer state stay fixed.
omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem normalize
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (sim : (sys M sem E).ISim (sys M sem E) R)
    (same : ∀ n u v, R n u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    {n : ℕ} (rel : R n u v) (live : v.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead v) :
    StuckAt M sem E u.1 u.2.1 u.2.2 v.2.2 := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases step : ∃ w, (sys M sem E).step u w
    · obtain ⟨w, st⟩ := step
      rcases sim.step _ _ _ _ rel st with ⟨_, _, _, move, _⟩ | ⟨m, lt, rest⟩
      · exact (hd.2 _ (.inl move)).elim
      obtain ⟨B, ρ, path, alive, dead⟩ := ih m lt rest
      exact ⟨B, ρ, (Sys.Reach.step st).trans path, alive, dead⟩
    obtain ⟨eq, gone⟩ := same _ _ _ rel
    rw [eq]
    refine ⟨_, _, .refl _, fun empty => live (by rw [gone empty, empty]), ?_, ?_⟩
    · intro bot
      obtain ⟨_, path, bot'⟩ := sim.bot _ _ _ rel bot
      rcases path.cases_head with e | ⟨_, move, _⟩
      · exact hd.1 (e.symm ▸ bot')
      · exact hd.2 _ (.inl move)
    · rintro _ (s | ⟨b, mv⟩)
      · exact step ⟨_, s⟩
      obtain ⟨_, _, _, move, _⟩ := sim.move _ _ _ _ _ rel mv
      exact hd.2 _ (.inr ⟨_, move⟩)

include hw he hs in
theorem shrink (sub : K ⊆ D) (kn : Known E K σ q) {r : E.Q}
    (hit : StuckAt M sem E D σ q r) : StuckAt M sem E K σ q r := by
  obtain ⟨_, _, run, live, hd⟩ := hit
  obtain ⟨⟨_, _, _⟩, path, _, eq⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (u := (D, σ, q)) (v := (K, σ, q)) ⟨sub, rfl⟩ run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨_, _, path, live, dead_names hw he hs (Known.reach hw path kn) hd⟩

include hw he hs in
theorem same_dead (eq : v.2 = u.2) (kn : Known E v.1 v.2.1 v.2.2)
    (live : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    StuckAt M sem E v.1 v.2.1 v.2.2 u.2.2 := by
  rcases u with ⟨_, _, _⟩
  rcases v with ⟨_, _, _⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨_, _, .refl _, live, dead_names hw he hs kn hd⟩

end SSA.Refinement.Reorder.Proofs.Handles
