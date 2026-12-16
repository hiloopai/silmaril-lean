module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Thread.PoolLawR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-! ## Where the fifth clause is asked -/

/-- In a dead state that is sound each thread waits: at an action of the model with no outcome, at
a `join` of a thread that runs, or at an `acquire` of a lock that is held. -/
theorem waits_of_dead_sound {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hG : Sound M sem E u)
    (hd : (sys M sem E).Dead u) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : u.2.1.pool.val t = some (c, p)) :
    ∃ z, FitsAt sem u.2.1 (E.part u.2.2) z ∧ Waits M u.1 u.2.1 z c := by
  obtain ⟨z, hF⟩ := hG.here.fits
  exact ⟨z, hF, waits_of_dead (D := u.1) (σ := u.2.1) (q := u.2.2) hd hF hG.here.nofault ht⟩

/-- **The order on runs from the order of today and the fifth clause**, which is asked beside each
environment at the two pools of one thread, where both are sound and their names are known. -/
theorem LeR.of_leS_pools (hW : NomSepAlg.W1 𝔸 W) {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeSRev M sem Sp D c c' p)
    (hst : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      Known E D₁ (Cfg.one T t c p o) q → Known E D₁ (Cfg.one T t c' p o) q →
      Sound M sem E (D₁, Cfg.one T t c p o, q) → Sound M sem E (D₁, Cfg.one T t c' p o, q) →
      ∀ q', StuckAt M sem E D₁ (Cfg.one T t c p o) q q' →
        StuckAt M sem E D₁ (Cfg.one T t c' p o) q q') : LeR M sem Sp D c c' p :=
  LeR.proof_of_leS_pools hW hSp h hst

/-! ## A relation with an index -/

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **The fifth clause from a relation with an index.**  The relation is kept by the steps and the
moves of the first pool; states in it have the same state of the environment; and a dead state of
the first, with a thread, comes by steps of the second to a dead state with a thread.  The last is
asked where both states are sound and their names are known. -/
theorem stuck_of_isim (hW : NomSepAlg.W1 𝔸 W)
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R)
    (hq : ∀ n u v, R n u v → v.2.2 = u.2.2)
    (hdead : ∀ n u v, R n u v → Sound M sem E u → Sound M sem E v →
      Known E u.1 u.2.1 u.2.2 → Known E v.1 v.2.1 v.2.2 → u.2.1.pool.dom ≠ ∅ →
      (sys M sem E).Dead u →
      ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v')
    {n : ℕ} {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R n (D, σ, q) (D, σ', q))
    (hK : Known E D σ q) (hK' : Known E D σ' q) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ', q)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' :=
  proof_stuck_of_isim hW h hq hdead hR hK hK' hG hG'

/-- **Two pools in a relation with an index, with the five clauses.** -/
theorem PoolLeR.of_isim (hW : NomSepAlg.W1 𝔸 W)
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R)
    (hq : ∀ n u v, R n u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hdead : ∀ n u v, R n u v → Sound M sem E u → Sound M sem E v →
      Known E u.1 u.2.1 u.2.2 → Known E v.1 v.2.1 v.2.2 → u.2.1.pool.dom ≠ ∅ →
      (sys M sem E).Dead u →
      ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v')
    {n : ℕ} {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R n (D, σ, q) (D, σ', q))
    (hK : Known E D σ q) (hK' : Known E D σ' q) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ', q)) : PoolLeR M sem E D σ σ' q :=
  ⟨PoolLe.of_isim h hq hR,
    stuck_of_isim hW h (fun n u v hR => (hq n u v hR).1) hdead hR hK hK' hG hG'⟩

/-! ## A pool that comes by steps to another -/

/-- **A pool that comes by steps to another pool, knowing more, is stuck where that pool is.**  The
pool `σ'` comes by steps to `σ`, knowing `D₂` then.  A run of `σ` knowing `D` to a dead state is,
renamed, a run of `σ` knowing `D₂` to a dead state; with the steps before it, it is a run of `σ'`. -/
theorem stuck_of_sreach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ, q)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' :=
  proof_stuck_of_sreach hW hE hsem hK hK' hD hr

/-- **A pool that comes by steps to another pool, knowing more, with the five clauses.** -/
theorem PoolLeR.of_sreach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ, q)) : PoolLeR M sem E D σ σ' q :=
  ⟨PoolLe.of_sreach hW hE hsem hK hK' hD hr, stuck_of_sreach hW hE hsem hK hK' hD hr⟩

end Pool

end SSA
