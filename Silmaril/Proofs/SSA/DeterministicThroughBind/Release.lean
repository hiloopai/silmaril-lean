module

public import Silmaril.SSA.DeterministicThrough.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-! Push a singleton's release ahead of the observer, using Neel Krishnaswami's
indexed simulation at its intermediate stage. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.DeterministicThroughBind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {D K : Finset A} {t ℓ : A} {T : Tbl A W F} {o : Option F} {p : Part A W F}
  {c : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

theorem release (w1 : NomSepAlg.W1 A W) (hl : ℓ ∈ D) (hc : Supports (↑D : Set A) c)
    (next : ∀ K, D ⊆ K → ∀ R r v, Held sem ℓ R r p v → DetThru M sem K c v) :
    DetThru M sem D (releaseN ℓ c) p := by
  intro E _ D₁ q t T o sub start fit D₂ σ₂ path empty
  have known := start.known (supports_releaseN (sub hl) (hc.mono sub))
  rcases path.cases_head with eq | ⟨_, st, rest⟩
  · have e := congrArg (fun v => v.2.1.pool.dom) eq
    exact (Finset.singleton_ne_empty t (e.trans empty)).elim
  have known' := known.step w1 st
  cases st with
  | @mk _ _ _ _ i B N _ hf step _ =>
    obtain rfl : i = t := Finset.mem_singleton.mp step.mem_pool
    have val : (Cfg.one T i (releaseN ℓ c) p o).pool.val i = some (releaseN ℓ c, p) :=
      FMap.val_single_self ..
    obtain ⟨r, v, T', rfl, rfl, act, rfl⟩ := step.release_inv val
    obtain ⟨a, p₀, p₁, hh, j, tab, inv, k, l, rfl⟩ := act.release_inv
    have held : Held sem ℓ a.fml r p v := ⟨a, p₀, p₁, hh, rfl, j, inv, k, l⟩
    let U := T.lkIns ℓ (a.fml, .free r)
    have ident : ((Cfg.one T i (releaseN ℓ c) p o).withTbl U).setThr i c v = Cfg.one U i c v o :=
      Cfg.one_setThr' U i (releaseN ℓ c) c p v o
    have fit' := step.fits fit
    simp only [Finset.union_empty, Finset.union_eq_left.mpr (known.supp_whole hf)] at known' rest
    change Known E D₁ (((Cfg.one T i (releaseN ℓ c) p o).withTbl U).setThr i c v) q at known'
    rw [ident] at known'
    change Fits sem (((Cfg.one T i (releaseN ℓ c) p o).withTbl U).setThr i c v) (E.part q) at fit'
    rw [ident] at fit'
    change (sys M sem E).SReach
      (D₁, ((Cfg.one T i (releaseN ℓ c) p o).withTbl U).setThr i c v, q) (D₂, σ₂, q) at rest
    rw [ident] at rest
    have ord : PoolLe M sem E D₁ (Cfg.one T i (releaseN ℓ c) p o) (Cfg.one U i c v o) q :=
      PoolLe.of_isim ar_isim (fun _ _ _ h => h.same)
        (ARRel.mid (Finset.Subset.refl _) tab held)
    exact (ShLeB387.of_poolLe ord).trans (next D₁ sub _ _ _ held E D₁ q i U o
      (Finset.Subset.refl _) known'.start fit' D₂ σ₂ rest empty)

end SSA.DeterministicThroughBind.Proofs
