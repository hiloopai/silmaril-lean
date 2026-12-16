module

public import Silmaril.SSA.TraceComparison.Defs
import Silmaril.SSA.PoolTraces.Comparison.Thms
import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms
import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms
import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/-! A bottom loop can only start with bottom or return immediately
to another bottom loop. On those feedback states use Krishnaswami's
mapped comparison with the names of the actual environment start. -/

public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml Y}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
  {D : Finset 𝔸} {q q' : E.Q} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

variable [∀ k, Nominal 𝔸 (S.Arg k)] {Z : Type u}
  [Nominal 𝔸 A] [Nominal 𝔸 Z] [Nominal 𝔸 Y]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  {sd s : Finset 𝔸} {c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {τ : A → Z}
  (H : UnifHyp M sem J J' sd c c' τ)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

namespace Proofs

-- Restrict the invariant to states and parts fixed by the known names.
private def bottomEntries (D : Finset 𝔸) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) : Set (A × Part 𝔸 W Fml) :=
  {z | z ∈ J D ∧ supp z.1 ⊆ D ∧ supp z.2 ⊆ D ∧ Tree.dagger c z.1 = ⊥}

include H in
private theorem bottom_safe (hD : sd ⊆ D) {a : A} {p : Part 𝔸 W Fml}
    (hm : (a, p) ∈ bottomEntries D J c) {G : Finset 𝔸} (hg : D ⊆ G) :
    M.SafeD sem (fun _ => sumPost Set.univ (bottomEntries D J c)) (fun _ => ∅) G (c a) p := by
  obtain ⟨hj, ha, hp, hb⟩ := hm
  have hs := H.hc D a p hD (Machine.supports_ret_of_supp ha) hj
  rcases Tree.bind_eq_bot ((Tree.dagger_fix c a).symm.trans hb) with h | ⟨y | b, h, hk⟩
  · rw [h]
    exact Machine.safeD_bot _ _ _ _
  · exact (Tree.bot_ne_ret y hk.symm).elim
  · rw [h] at hs ⊢
    apply Machine.safeD_ret (hs.supports.mono (Finset.coe_subset.mpr hg))
    exact ⟨hs.unfold.ret _ rfl, Machine.supp_subset_of_supports_ret_inr hs.supports, hp, hk⟩

include H hle in
private theorem bottom_mapped (hD : sd ⊆ D) :
    MappedLoopHyp M sem (fun _ => bottomEntries D J c) J' (bottomEntries D J c) D c c' τ id := by
  have h := H.mono hD
  refine {
    hW := h.hW, hM := h.hM, hE := h.hE, hI := h.hI, hsem := h.hsem
    hJ := fun _ _ _ => Set.Subset.rfl, hJ' := h.hJ', hcs := h.hcs, hcs' := h.hcs'
    hlam := h.hτs, hrho := fun _ _ _ => rfl
    hc := fun _ _ _ hg _ hm => bottom_safe H hD hm hg, hc' := h.hc'
    hK := ?_, hJK := fun _ => Set.Subset.rfl, hN := ?_, hKJ := fun _ _ _ _ _ hm _ _ _ _ => hm
    hle := ?_ }
  · intro π hπ a p hm
    have ha : π • a = a := smul_eq_of_fixes_supp fun i hi => hπ i (hm.2.1 hi)
    have hp : π • p = p := smul_eq_of_fixes_supp fun i hi => hπ i (hm.2.2.1 hi)
    rwa [ha, hp]
  · exact fun _ _ hm => hm.2.1.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro n G a b p hg ha _ he hm _
    change τ a = b at he
    rw [← he, Tree.bind_rmap_id]
    exact Le.rounds_unif H hle n (hD.trans hg) ha (H.hJ _ _ hg hm.1)

include H hle in
theorem unif_of_bot {a : A} {p : Part 𝔸 W Fml}
    (hsd : sd ⊆ s) (ha : Supports (↑s : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J s) (hb : Tree.dagger c a = ⊥) :
    Le M sem s (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have ht := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd ha
  have hm' := H.hτJ s a p hm
  have hfin := showsFin_unif H hle hsd ha hm
  have hentry (D : Finset 𝔸) (hs : s ⊆ D) (hp : supp p ⊆ D) : (a, p) ∈ bottomEntries D J c :=
    ⟨H.hJ s D hs hm, (supp_subset (Tree.supports_ret_iff.mp ha)).trans hs, hp, hb⟩
  refine ⟨Machine.SafeD.dagger H.hcs H.hc hsd ha hm, Machine.SafeD.dagger H.hcs' H.hc' hsd ht hm',
    hfin.ends, hfin.covers, ?_, ?_⟩
  · intro E _ D q t T o hs hk _ hf q' hv
    exact divAt_loop (bottom_mapped H hle (hsd.trans hs)) Finset.Subset.rfl
      (ha.mono (Finset.coe_subset.mpr hs)) (ht.mono (Finset.coe_subset.mpr hs)) rfl
      (hentry D hs hk.part) (H.hJ' s D hs hm') hk hf q' hv
  · intro E _ D q t T o hs hk _ hf hi
    exact infs_loop (bottom_mapped H hle (hsd.trans hs)) Finset.Subset.rfl
      (ha.mono (Finset.coe_subset.mpr hs)) (ht.mono (Finset.coe_subset.mpr hs)) rfl
      (hentry D hs hk.part) (H.hJ' s D hs hm') hk hf hi

end Proofs
end SSA.Pool.RoundPrefix
