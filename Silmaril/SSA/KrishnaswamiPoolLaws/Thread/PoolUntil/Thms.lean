module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUntil.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolReplace.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolBeside.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUntil.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}

/-- **(P3), as an order between pools, with the invariant** (`ShowsLeS.replace`).  If `c'` shows what `c`
shows at `p`, a pool with the thread `t` at `c`, none of whose runs beside `E` comes to a fault, is
below the pool with `t` at `c'`. -/
theorem ShowsLeS.poolLe [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W)
    (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShowsLeS M sem Sp s c c' p)
    (hc' : Supports (↑s : Set 𝔸) c')
    (hsD : s ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLe M sem E D σ (σ.setThr t c' p) q := by
  obtain ⟨h1, h2, h3, h4⟩ := h.replace hW hM hE hI hsem hc' hsD ht hK hG hSp
  exact ⟨h1, h2, h3, h4⟩

/-- **(P3), as an order between pools.**  If `c ≤ c'` at `p`, for a thread that may stop with a part of
`Sp`, a good pool with the thread `t` at `c`, beside an environment with names and with the names of
the state known, is below the pool with `t` at `c'`: if `t` may stop with a part of `Sp` by its run token
in the pool. -/
theorem LeSRev.poolLe_via_shows [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeSRev M sem Sp s c c' p)
    (hsD : s ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLe M sem E D σ (σ.setThr t c' p) q :=
  h.shows.poolLe hW hM hE hI hsem h.safe'.supports hsD ht hK (GoodRev.sound (u := (D, σ, q)) hG) hSp

end Pool

end SSA
