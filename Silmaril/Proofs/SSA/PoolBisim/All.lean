module

public import Silmaril.Proofs.SSA.PoolBisim.Bridge

/-!
# Simultaneous replacement in a pool by induction on its initial thread domain

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {σ τ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸} {q : E.Q}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hM hE hI hsem

/-- It suffices to replace the finitely many threads of the initial pool. Each
application of the one-thread result already handles later forks. -/
private theorem poolLe_many
    (hσ : Known E D σ q) (hτ : Known E D τ q) (hf : Fits sem σ (E.part q))
    (hg : Good M sem D σ (E.part q) ∨ LocalEnabled M)
    (hr : PRel (fun _ _ => True) Eq σ τ)
    (ht : ∀ t c d p, σ.pool.val t = some (c, p) → τ.pool.val t = some (d, p) →
      c = d ∨ (Replaces M sem p d c ∧
        (M.SafeD sem (fun _ => Set.univ) (σ.stopPost sem t) D d p ∨ LocalEnabled M))) :
    PoolLe M sem E D σ τ q := by
  have heq : ∀ a ∉ σ.pool.dom, σ.pool.val a = τ.pool.val a := by
    intro a ha
    have hn := FMap.not_mem_dom_iff.1 ha
    exact hn.trans (hr.pool.none_left hn).symm
  generalize hs : σ.pool.dom = S₀ at heq
  have hS : S₀ ⊆ σ.pool.dom := by rw [← hs]
  clear hs
  induction S₀ using Finset.induction_on generalizing σ with
  | empty =>
    have ep := FMap.ext_val (funext fun a => heq a (Finset.notMem_empty a))
    have eo : σ.out = τ.out := FMap.ext_val (funext fun a => by
      rcases hr.out a with ⟨h, h'⟩ | ⟨x, y, hx, hy, hxy, hp⟩
      · exact h.trans h'.symm
      · rw [hx, hy, Prod.ext hxy hp.symm])
    obtain rfl : σ = τ := by
      cases σ
      cases τ
      obtain ⟨et, er, _, _, ek⟩ := hr
      simp only [Cfg.mk.injEq]
      exact ⟨et.symm, ep, ek.symm, eo, er.symm⟩
    exact PoolLe.refl _ _ _
  | @insert a A ha ih =>
    obtain ⟨⟨c, p⟩, hc⟩ := FMap.mem_dom_iff.1 (hS (Finset.mem_insert_self a A))
    obtain ⟨d, hd, _⟩ := hr.thr hc
    let ρ := σ.setThr a d p
    have hr' : PRel (fun _ _ => True) Eq ρ τ := by
      rw [← Cfg.setThr_self hd]
      exact hr.setThr a trivial p
    have hf' := hr'.fits_iff.1 (hr.fits_iff.2 hf)
    have hρ := hσ.setThr hc (Cfg.supports_thr hτ.pool hd).2.1
    obtain ⟨hle, hg'⟩ : PoolLe M sem E D σ ρ q ∧
        (Good M sem D ρ (E.part q) ∨ LocalEnabled M) := by
      rcases ht a c d p hc hd with rfl | ⟨hcd, hs⟩
      · rw [show ρ = σ from Cfg.setThr_self hc]
        exact ⟨PoolLe.refl _ _ _, hg⟩
      · have hswap : Swap M sem ρ σ := ⟨a, d, c, p, FMap.val_insert_self _ _ _, hcd,
          (Cfg.setThr_self hc).symm.trans (Cfg.setThr_setThr ..).symm⟩
        refine ⟨poolLe_swap hW hM hE hI hsem hσ hρ hf' hg hswap, ?_⟩
        rcases hg with hg | hl
        · rcases hs with hs | hl
          · exact Or.inl (hg.of_setThr (fun _ _ _ _ => subset_rfl) rfl subset_rfl subset_rfl
              hf' (fun _ _ h => h) hs)
          · exact Or.inr hl
        · exact Or.inr hl
    refine hle.trans (ih hρ hf' hg' hr' ?_ ?_ ?_)
    · intro t c' d' p' hc' hd'
      by_cases hta : t = a
      · subst t
        have he := (FMap.val_insert_self σ.pool a (d, p)).trans hd.symm
        exact Or.inl (Prod.mk.inj (Option.some.inj (hc'.symm.trans (he.trans hd')))).1
      · exact ht t c' d' p' ((FMap.val_insert_of_ne _ hta _).symm.trans hc') hd'
    · intro t htA
      by_cases hta : t = a
      · subst t
        exact (FMap.val_insert_self _ _ _).trans hd.symm
      · exact (FMap.val_insert_of_ne _ hta _).trans (heq t (by simp [hta, htA]))
    · rw [← hr'.pool.dom_eq, hr.pool.dom_eq]
      exact (Finset.subset_insert a A).trans hS

/-- Pointwise first-segment bisimulation transports all four pool observations
in two good pools or for a locally enabled machine. -/
theorem poolLe_all
    (hok : LocalEnabled M ∨ (Good M sem D σ (E.part q) ∧ Good M sem D τ (E.part q)))
    (hσ : Known E D σ q) (hτ : Known E D τ q)
    (hf : Fits sem σ (E.part q)) (hr : PRel M.Bisim Eq σ τ) : PoolLe M sem E D σ τ q := by
  refine poolLe_many hW hM hE hI hsem hσ hτ hf (hok.symm.imp_left And.left)
    (hr.mono (fun _ _ _ => trivial) (fun _ _ e => e)) ?_
  intro t c d p hc hd
  obtain ⟨d', hd', hb⟩ := hr.thr hc
  obtain rfl : d' = d := (Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))).1
  rcases hok with hl | ⟨hg, hg'⟩
  · exact Or.inr ⟨Or.inr ⟨Or.inl hl, hb⟩, Or.inr hl⟩
  · have hsafe := hg'.safe t _ p hd
    have he : τ.stopPost sem t = σ.stopPost sem t := by unfold Cfg.stopPost; rw [hr.tok]
    rw [he] at hsafe
    exact Or.inr ⟨replaces_of_safe hb (hg.safe t c p hc) hsafe, Or.inl hsafe⟩

/-- In a good pool, replace any collection of thread trees by matching trees at
their respective parts and stop postconditions. -/
theorem poolLe_all_tRef
    (hσ : Known E D σ q) (hτ : Known E D τ q) (hg : Good M sem D σ (E.part q))
    (hr : PRel (fun _ _ => True) Eq σ τ)
    (ht : ∀ t c d p, σ.pool.val t = some (c, p) → τ.pool.val t = some (d, p) →
      c = d ∨ M.TRef sem (fun _ => Set.univ) (σ.stopPost sem t) D c d p) :
    PoolLe M sem E D σ τ q := by
  refine poolLe_many hW hM hE hI hsem hσ hτ hg.fits (Or.inl hg) hr ?_
  intro t c d p hc hd
  rcases ht t c d p hc hd with h | h
  · exact Or.inl h
  · exact Or.inr ⟨replaces_of_ref h, Or.inl h.unfold.safe'⟩

theorem observations_all
    (hok : LocalEnabled M ∨ (Good M sem D σ (E.part q) ∧ Good M sem D τ (E.part q)))
    (hσ : Known E D σ q) (hτ : Known E D τ q)
    (hf : Fits sem σ (E.part q)) (hr : PRel M.Bisim Eq σ τ) :
    observations M sem E D σ q = observations M sem E D τ q := by
  apply Set.Subset.antisymm
  · exact observations_subset.2 (poolLe_all hW hM hE hI hsem hok hσ hτ hf hr)
  · exact observations_subset.2 (poolLe_all hW hM hE hI hsem (hok.imp_right And.symm) hτ hσ (hr.fits_iff.2 hf)
      (hr.flip.mono (fun _ _ h => h.symm) fun _ _ h => h.symm))

theorem observations_all_tEq
    (hσ : Known E D σ q) (hτ : Known E D τ q) (hg : Good M sem D σ (E.part q))
    (hr : PRel (fun _ _ => True) Eq σ τ)
    (ht : ∀ t c d p, σ.pool.val t = some (c, p) → τ.pool.val t = some (d, p) →
      c = d ∨ M.TEq sem (fun _ => Set.univ) (σ.stopPost sem t) D c d p) :
    observations M sem E D σ q = observations M sem E D τ q := by
  have he : τ.stopPost sem = σ.stopPost sem := by unfold Cfg.stopPost; rw [hr.tok]
  have hg' : Good M sem D τ (E.part q) := by
    refine ⟨hr.fits_iff.2 hg.fits, ?_⟩
    intro t d p hd
    obtain ⟨c, hc, _⟩ := hr.thr' hd
    rw [he]
    rcases ht t c d p hc hd with rfl | h
    · exact hg.safe _ _ _ hc
    · exact h.unfold.safe'
  apply Set.Subset.antisymm
  · exact observations_subset.2 (poolLe_all_tRef hW hM hE hI hsem hσ hτ hg hr
      (fun t c d p hc hd => (ht t c d p hc hd).imp_right Machine.TEq.tRef))
  · refine observations_subset.2 (poolLe_all_tRef hW hM hE hI hsem hτ hσ hg'
      (hr.flip.mono (fun _ _ h => h) fun _ _ h => h.symm) ?_)
    intro t d c p hd hc
    rw [he]
    exact (ht t c d p hc hd).imp Eq.symm (fun h => h.symm.tRef)

end SSA.PoolBisim.Proofs
