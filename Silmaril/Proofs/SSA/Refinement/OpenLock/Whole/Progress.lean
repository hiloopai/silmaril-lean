module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms

/-! Full ownership forces progress. Transfer refusal after a simulated prefix. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R R' : F} {p a b : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {c d r : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

omit [∀ k, Nominal A (S.Ret k)] in
theorem free {g : Part A W F} (fit : Fits sem σ g) (val : σ.pool.val t = some (c, p))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ v, σ.lk.val ℓ = some (R, .free v) := by
  obtain ⟨_, hz⟩ := fit
  obtain ⟨_, e, _⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some val))
  exact free_of_full hz.agree full (hz.thr_join val e)

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {s : Finset A}

theorem acquire_steps {v : Part A W F}
    (hg : GoodRev M sem D σ (E.part q))
    (val : σ.pool.val t = some (acquireN ℓ r, p))
    (tab : σ.lk.val ℓ = some (R, .free v)) :
    ∃ w, (sys M sem E).step (D, σ, q) w := by
  obtain ⟨_, hz⟩ := hg.fits
  obtain ⟨_, hs⟩ := can_acquireRev hz val (hg.safe t _ _ val) tab
  exact ⟨_, EStep.mk hz hs (Finset.disjoint_empty_left _)⟩

theorem full_steps (hg : GoodRev M sem D σ (E.part q))
    (val : σ.pool.val t = some (acquireN ℓ r, p))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ w, (sys M sem E).step (D, σ, q) w := by
  obtain ⟨_, tab⟩ := free hg.fits val full
  exact acquire_steps hg val tab

/-- A simulation can stutter on enabled prefixes. Once the left can take no
step, the pools and environment states must coincide. The known names may differ. -/
theorem transfer [MulAction (FinPerm A) E.Q]
    (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    {L : ℕ → Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop}
    {n : ℕ} {τ : Cfg A S W F X} {q' : E.Q}
    (sim : (sys M sem E).ISim (sys M sem E) L)
    (same : ∀ i v w, L i v w → GoodRev M sem v.1 v.2.1 (E.part v.2.2) →
      (∀ v', ¬ (sys M sem E).step v v') → w.2 = v.2)
    (ini : L n (D, σ, q) (D, τ, q))
    (good : GoodRev M sem D σ (E.part q)) (known : Known E D τ q)
    (h : Pool.StuckAt M sem E D σ q q') : Pool.StuckAt M sem E D τ q q' := by
  obtain ⟨d, σ', path, live, dead⟩ := h
  obtain ⟨⟨d', τ', endpt⟩, i, path', rel⟩ := sim.reach ini path
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same i _ _ rel (GoodRev.reach path good)
    (fun _ st => dead.2 _ (.inl st)))
  exact ⟨d', _, path', live, dead_names hW hE hsem (Known.reach hW path' known) dead⟩

end SSA.Refinement.OpenLock.Whole.Proofs
