module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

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

/-- The end of a nonempty path fits by its last step or move. -/
theorem reach_fits {u w} (path : (sys M sem E).Reach u w) (fit : Fits sem u.2.1 (E.part u.2.2)) :
    Fits sem w.2.1 (E.part w.2.2) := by
  rcases Relation.ReflTransGen.cases_tail path with eq | ⟨_, _, st | ⟨_, mv⟩⟩
  · exact eq.symm ▸ fit
  · cases st with
    | mk hf step _ => exact step.fits ⟨_, hf⟩
  · cases mv with
    | mk _ _ _ hf _ => exact hf

/-- A reachable, fault-free acquire has a local unheld share, even if it cannot step. -/
theorem permission (ok : ¬ LocalOutcomes.LocalFault M sem D σ)
    (val : σ.pool.val t = some (acquireN ℓ r, p)) :
    ∃ cl a, cl.held = false ∧ Join a (cell W ℓ cl) p := by
  by_contra no
  exact ok ⟨t, _, p, val, _, _, rfl, no⟩

theorem acquire_steps {v : Part A W F}
    (fit : Fits sem σ (E.part q)) (ok : ¬ LocalOutcomes.LocalFault M sem D σ)
    (val : σ.pool.val t = some (acquireN ℓ r, p))
    (tab : σ.lk.val ℓ = some (R, .free v)) :
    ∃ w, (sys M sem E).step (D, σ, q) w := by
  obtain ⟨_, hz⟩ := fit
  obtain ⟨_, _, h, j⟩ := permission ok val
  obtain ⟨_, _, _, _, _, act⟩ := hz.acquire val h j tab
  exact ⟨_, EStep.mk hz (Step.acquire val act) (Finset.disjoint_empty_left _)⟩

theorem full_steps (fit : Fits sem σ (E.part q))
    (val : σ.pool.val t = some (acquireN ℓ r, p))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ w, (sys M sem E).step (D, σ, q) w := by
  obtain ⟨_, tab⟩ := free fit val full
  obtain ⟨_, hz⟩ := fit
  obtain ⟨_, _, _, _, _, act⟩ := hz.acquire val rfl full tab
  exact ⟨_, EStep.mk hz (Step.acquire val act) (Finset.disjoint_empty_left _)⟩

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]

/-- A simulation can stutter on enabled prefixes. Once the left can take no
step, the pools and environment states must coincide. The known names may differ. -/
theorem transfer [MulAction (FinPerm A) E.Q]
    (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    {L : ℕ → Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop}
    {n : ℕ} {τ : Cfg A S W F X} {q' : E.Q}
    (sim : (sys M sem E).ISim (sys M sem E) L)
    (same : ∀ i v w, L i v w → Fits sem v.2.1 (E.part v.2.2) →
      (∀ v', ¬ (sys M sem E).step v v') → w.2 = v.2)
    (ini : L n (D, σ, q) (D, τ, q))
    (fit : Fits sem σ (E.part q)) (known : Known E D τ q)
    (h : Pool.StuckAt M sem E D σ q q') : Pool.StuckAt M sem E D τ q q' := by
  obtain ⟨d, σ', path, live, dead⟩ := h
  obtain ⟨⟨d', τ', endpt⟩, i, path', rel⟩ := sim.reach ini path
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same i _ _ rel (reach_fits path fit)
    (fun _ st => dead.2 _ (.inl st)))
  exact ⟨d', _, path', live, dead_names hW hE hsem (Known.reach hW path' known) dead⟩

end SSA.Refinement.OpenLock.Whole.Proofs
