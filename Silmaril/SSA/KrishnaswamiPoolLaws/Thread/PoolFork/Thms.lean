module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLaws.Thread.PoolFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFork.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- **(P3), for two threads, with the invariant.**  If `c₁'` shows what `c₁` shows and `c₂'` what `c₂` shows, a
pool with the thread `t₁` at `c₁` and the thread `t₂` at `c₂` is below the pool with `t₁` at `c₁'` and `t₂` at `c₂'`:
if no run of the pool comes to a fault, and no run of the pool with `c₁'` for `t₁`. -/
theorem ShowsLeS.poolLe₂ (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : ShowsLeS M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : ShowsLeS M sem Sp₂ s₂ c₂ c₂' p₂)
    (hc₁ : Supports (↑s₁ : Set 𝔸) c₁') (hc₂ : Supports (↑s₂ : Set 𝔸) c₂')
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ.setThr t₁ c₁' p₁, q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  ShowsLeS.proof_poolLe₂ hW hM hE hI hsem h₁ h₂ hc₁ hc₂ hs₁ hs₂ hne ht₁ ht₂ hK hG hG' hSp₁ hSp₂

/-- **(union), from validity on runs.**  A pool of two threads with no result, each valid on runs
with its part, comes to no fault beside `E`: each is valid beside `E` with the other
(`sound_two`). -/
theorem ValidRuns.sound_two (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post₁ Post₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : ValidRuns M sem Post₁ Sp₁ s₁ c₁ p₁) (h₂ : ValidRuns M sem Post₂ Sp₂ s₂ c₂ p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸}
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅) {q : E.Q}
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    Sound M sem E (D, σ, q) :=
  ValidRuns.proof_sound_two hW hM hE hI hsem h₁ h₂ hs₁ hs₂ ht₁ ht₂ hdom hout hK hfit hSp₁ hSp₂

/-- **(P3), for the two threads of a pool, from validity on runs.**  Let the pool have the threads `t₁`
at `c₁` and `t₂` at `c₂`, no other and no result, and let none of its runs beside `E` come to a fault.  If `c₁'`
shows what `c₁` shows and `c₂'` what `c₂` shows, and `c₁'` and `c₂` are valid on runs with their parts, the pool
is below the pool with `c₁'` and `c₂'`.  The pool between the two, with `c₁'` and `c₂`, has the invariant by
(union).  This is what the step of `fork` asks, of the child and the parent. -/
theorem ShowsLeS.poolLe₂_valid (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post₁ Post₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : ShowsLeS M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : ShowsLeS M sem Sp₂ s₂ c₂ c₂' p₂)
    (hv₁ : ValidRuns M sem Post₁ Sp₁ s₁ c₁' p₁) (hv₂ : ValidRuns M sem Post₂ Sp₂ s₂ c₂ p₂)
    (hc₂ : Supports (↑s₂ : Set 𝔸) c₂')
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hdom : σ.pool.dom ⊆ {t₁, t₂}) (hout : σ.out.dom = ∅) {q : E.Q}
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  ShowsLeS.proof_poolLe₂_valid hW hM hE hI hsem h₁ h₂ hv₁ hv₂ hc₂ hs₁ hs₂ hne ht₁ ht₂ hdom hout hK hG hSp₁ hSp₂

/-- **(P3), for two threads.**  If `c₁ ≤ c₁'` and `c₂ ≤ c₂'`, a good pool with the thread `t₁` at `c₁` and the
thread `t₂` at `c₂` is below the pool with `t₁` at `c₁'` and `t₂` at `c₂'`. -/
theorem LeSRev.poolLe₂_via_shows (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : LeSRev M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : LeSRev M sem Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  ShowsLeS.poolLe₂ hW hM hE hI hsem h₁.shows h₂.shows h₁.safe'.supports h₂.safe'.supports hs₁
    hs₂ hne ht₁ ht₂ hK (GoodRev.sound (u := (D, σ, q)) hG)
    (GoodRev.sound (u := (D, σ.setThr t₁ c₁' p₁, q)) (hG.setThr ht₁ h₁.safe' hs₁ hSp₁)) hSp₁ hSp₂

end Pool

end SSA
