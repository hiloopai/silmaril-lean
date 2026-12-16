module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Before
public import Silmaril.Proofs.SSA.Refinement.Reorder.Show

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLawForkPast.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

section Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} {G : Finset 𝔸}

private theorem lk_lead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) :
    (sys M sem E).Lead (sys M sem E) (LkRel M sem E G t P Q κ) (Shows M sem E G) where
  step u v u' hR hstep := by
    cases hR with
    | @mk D D' D₀ σ τ q a pp pp' pc ps hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) (hK.mono hD₀) hstep
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := hone s hs.mem_pool
        obtain ⟨pc₁, pp₁, pp₁', z₀, b, T', rfl, rfl, hPr, -, -, -, -, -, -, -, -⟩ :=
          hs.fork_inv hM.thr_s
        have haD : a ∈ D := hD' haD'
        have hbD : b ∉ D := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self b)
          (Finset.mem_union_left _ h)
        obtain ⟨π, hπ⟩ : ∃ π : FinPerm 𝔸, π = FinPerm.swap a b := ⟨_, rfl⟩
        have hπb : π b = a := by rw [hπ]; exact FinPerm.swap_apply_right a b
        have hfix : ∀ c ∈ D₀, π c = c := fun c hc => by
          rw [hπ]
          exact FinPerm.swap_apply_of_ne_of_ne (fun e => haD₀ (e ▸ hc))
            (fun e => hbD (hD₀ (e ▸ hc)))
        have eq : π • q = q := hK.state π fun c hc => hfix c (Finset.mem_coe.1 hc)
        have eσ : π • σ = σ := hK.pool π fun c hc => hfix c (Finset.mem_coe.1 hc)
        have et : π s = s := hfix s (Cfg.supports_thr hK.pool hM.thr_s).1
        have eg : π • E.part q = E.part q := by
          rw [← hN.part π (fun c hc => hfix c (hG hc)) q, eq]
        have hs' : Step M sem σ (E.part q) s {a} {a} (π • σ₁) := by
          have h1 := hs.smul hE hsem π
          rw [eσ, eg, et, Finset.map_singleton] at h1
          exact hπb ▸ h1
        obtain ⟨pc₂, pp₂, pp₂', z₂, a₂, T₂, eB, -, -, hpc₂, hjc₂, -, -, hact₂, -, -, eσ'⟩ :=
          hs'.fork_inv hM.thr_s
        obtain rfl : a = a₂ := Finset.singleton_injective eB
        obtain ⟨-, hjb₂, rfl⟩ := hact₂.fork_inv
        obtain rfl : pc₂ = pc := hPr ps pc₂ pc hpc₂ hpc ⟨pp₂, join_comm hjc₂⟩
          ⟨pp, join_comm hM.split⟩
        obtain rfl : pp₂ = pp := join_cancel (join_comm hjc₂) (join_comm hM.split)
        obtain rfl : pp₂' = pp' := join_func hjb₂ hM.hd
        have eτ : π • σ₁ = τ := eσ'.trans hM.eq.symm
        have hDu : D ⊆ D ∪ {b} ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have emap : (D ∪ {b} ∪ supp z.1).map π.toEmbedding = D ∪ {b} ∪ supp z.1 := by
          rw [hπ]
          exact FinPerm.map_swap_of_mem (hDu haD) (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
        have h := Shows.rename (M := M) hW hE hsem hN hK' ((hG.trans hD₀).trans hDu) (π := π)
          (fun c hc => hfix c (hG hc)) ∅
        rw [eq, eτ, Finset.union_empty, emap] at h
        exact Shows.fewer hW hE hsem h (hD'.trans hDu)
  move := (Pool.lk_lead hW hE hsem hN).move
  bot := (Pool.lk_lead hW hE hsem hN).bot

theorem fork_late (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (nf : Free M sem E u) (fit : Fits sem u.2.1 (E.part u.2.2))
    (h : LkRel M sem E G t P Q κ u v) : Shows M sem E G u v := by
  refine Shows.of_lead hW (lk_lead hW hE hsem hN) (fun _ _ h => h.same) ?_ h
  intro x y run rel
  cases rel with
  | mk _ _ _ _ _ _ _ _ pair _ => exact no_dead_fork nf fit run pair.thr_s

end Late

end SSA.Refinement.Reorder.Proofs
