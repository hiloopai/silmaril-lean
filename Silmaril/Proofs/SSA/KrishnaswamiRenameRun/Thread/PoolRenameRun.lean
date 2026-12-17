module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms
public import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolRenameRun.lean
   Revision 4a624ed5280b4ac5e75b33e45f8e074778a19d78. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem renames_sys (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).Renames stSmul Prod.fst (fun s => Known E s.1 s.2.1 s.2.2) where
  mul π ρ s := by
    show ((s.1.map (π * ρ).toEmbedding, (π * ρ) • s.2.1, (π * ρ) • s.2.2) : _ × _ × _) =
      ((s.1.map ρ.toEmbedding).map π.toEmbedding, π • ρ • s.2.1, π • ρ • s.2.2)
    rw [mul_smul, mul_smul, Finset.map_map]
    rfl
  nm_act _ _ := rfl
  fixes π s hK hπ := by
    show ((s.1.map π.toEmbedding, π • s.2.1, π • s.2.2) : _ × _ × _) = s
    rw [FinPerm.map_eq_of_fixes hπ, hK.pool π hπ, hK.state π hπ]
  sim π s hK hπ := sys_smul hE hsem hK.env hπ
  keep s s' hK ht := by
    rcases ht with hs | ⟨acc, hm⟩
    · refine ⟨hK.step hW hs, ?_⟩
      cases hs with
      | mk hF hs hd => exact Finset.subset_union_left.trans Finset.subset_union_left
    · refine ⟨hK.move hm, ?_⟩
      cases hm with
      | mk hF hm hmv hfit hd => exact Finset.subset_union_left.trans Finset.subset_union_left

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem Infs.rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q) {F : Set 𝔸} (hF : F.Infinite)
    (h : Infs M sem E D σ q) :
    ((sys M sem E).into
      (Sys.Renamed (sys M sem E) stSmul Prod.fst (D, σ, q) F (sys M sem E).Inf)).Inf (D, σ, q) :=
  Sys.Inf.rename (renames_sys hE hsem hW) (s₀ := (D, σ, q)) hK hF h

theorem Div.rename_pool (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q) {F : Set 𝔸} (hF : F.Infinite)
    (h : (sys M sem E).Div (D, σ, q)) :
    ((sys M sem E).into
      (Sys.Renamed (sys M sem E) stSmul Prod.fst (D, σ, q) F (sys M sem E).Div)).Div (D, σ, q) :=
  Sys.Div.rename (renames_sys hE hsem hW) (s₀ := (D, σ, q)) hK hF h

theorem Infs.within (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q) {F : Set 𝔸} (hF : F.Infinite)
    (h : Infs M sem E D σ q) :
    ((sys M sem E).into fun u => (↑u.1 : Set 𝔸) ⊆ ↑D ∪ F).Inf (D, σ, q) :=
  Sys.Sim.inf (R := Eq)
    (Sys.Sim.of_le
      (U := (sys M sem E).into
        (Sys.Renamed (sys M sem E) stSmul Prod.fst (D, σ, q) F (sys M sem E).Inf))
      (V := (sys M sem E).into fun u => (↑u.1 : Set 𝔸) ⊆ ↑D ∪ F)
      (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ b _ h => ⟨b, ⟨h.1, h.2.1⟩, id⟩) fun _ h => h) rfl
    (Infs.rename hE hsem hW hK hF h)

end SC.Pool.Proofs

end SSA
