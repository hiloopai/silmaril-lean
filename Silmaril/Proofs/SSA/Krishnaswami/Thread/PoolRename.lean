module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRename.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem EStep.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q : Type u} [SMul (FinPerm 𝔸) Q] {part : Q → Part 𝔸 W Fml}
    (hpart : ∀ q, part (π • q) = π • part q) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q}
    (h : EStep M sem part u u') : EStep M sem part (stSmul π u) (stSmul π u') := by
  cases h with
  | @mk D σ σ' q t B N z hF hs hd =>
    have hF' := hF.smul hsem π
    have hs' := hs.smul hE hsem π
    rw [← hpart] at hF' hs'
    have hd' : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
      rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
      exact (Finset.disjoint_map _).2 hd
    have h1 := EStep.mk (D := D.map π.toEmbedding) hF' hs' hd'
    show EStep M sem part (D.map π.toEmbedding, π • σ, π • q)
      ((D ∪ N ∪ supp z.1).map π.toEmbedding, π • σ', π • q)
    rw [Finset.map_union, Finset.map_union, map_supp]
    exact h1

theorem EMove.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q : Type u} [SMul (FinPerm 𝔸) Q] {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    (hpart : ∀ q, part (π • q) = π • part q)
    (hmv : ∀ q B N l q', mv q B N l q' →
      mv (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • q'))
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove (S := S) sem part mv u u') :
    EMove sem part mv (stSmul π u) (stSmul π u') := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hm hmv' hfit hd =>
    have hF' := hF.smul hsem π
    have hmv'' := hmv'.smul hsem π
    have hfit' := hfit.smul hsem π
    rw [← hpart] at hF' hmv'' hfit'
    rw [← hpart] at hmv''
    have hd' : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
      rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
      exact (Finset.disjoint_map _).2 hd
    have h1 := EMove.mk (D := D.map π.toEmbedding) hF' (hmv _ _ _ _ _ hm) hmv'' hfit' hd'
    show EMove sem part mv (D.map π.toEmbedding, π • σ, π • q)
      ((D ∪ N ∪ supp z.1).map π.toEmbedding, π • σ', π • q')
    rw [Finset.map_union, Finset.map_union, map_supp]
    exact h1

section Named

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G D : Finset 𝔸} {π : FinPerm 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}

theorem proof_sys_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hπ : ∀ a ∈ G, π a = a) :
    Sys.Sim (sys M sem E) (sys M sem E) (fun u v => v = stSmul π u) where
  step u v u' hR hs := by
    subst hR
    exact ⟨_, EStep.proof_smul hE hsem π (hN.part π hπ) hs, rfl⟩
  move u v b u' hR hm := by
    subst hR
    exact ⟨b, _, EMove.proof_smul hsem π (hN.part π hπ)
      (fun q B N l q' h => hN.move π hπ q B N l b q' h) hm, id, rfl⟩
  bot u v hR hb := by
    subst hR
    obtain ⟨t, p, ht⟩ := hb
    exact ⟨π t, π • p, (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

theorem Ends.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hπ : ∀ a ∈ G, π a = a) (h : Ends M sem E D σ q σ' q') :
    Ends M sem E (D.map π.toEmbedding) (π • σ) (π • q) (π • σ') (π • q') := by
  obtain ⟨he, D', hr⟩ := h
  obtain ⟨_, hr', rfl⟩ := (proof_sys_smul hE hsem hN hπ).reach (R := fun u v => v = stSmul π u) rfl hr
  refine ⟨?_, _, hr'⟩
  rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty]

end Named

end Pool

end SSA
