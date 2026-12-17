module

public import Silmaril.SSA.RunCong.Choice.Defs
public import Silmaril.SSA.RunCong.Choice.Prefix.Thms

/-!
From agreement of base prefixes to all five observations of a region.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Pool

variable {Y : Type u} [Nominal 𝔸 Y] {a a' : Tree S.R X}
  {k : X → Tree (thrSigF 𝔸 Fml S).R Y}

theorem RunChoice.bind_thrF_of_agreeNom_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ b w, M.step b w ≠ some ∅)
    (hp : supp p ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (ha' : Supports (↑D : Set 𝔸) a')
    (hk : FunSupports (↑D : Set 𝔸) k)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind (Tree.thrF a) k) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind (Tree.thrF a') k) p)
    (hag : M.AgreeNom D a a' p.1) :
    EquivR M sem Sp D (Tree.bind (Tree.thrF a) k) (Tree.bind (Tree.thrF a') k) p := by
  apply EquivR.of_cut hW hE hI hsem hnb hv hv'
  have hp₁ : supp p.1 ⊆ D :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  have hd : FunSupports (↑D : Set 𝔸)
      (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :=
    fun π _ x => Tree.smul_ret π _
  have h1 := Tree.thrF_supports (Fml := Fml) ha
  have h2 := Tree.thrF_supports (Fml := Fml) ha'
  have ht := Tree.funSupports_cutThen hk
  rw [Tree.cut_bind h1, Tree.cut_bind h2]
  refine Machine.AgreeNom.bind hE hI hW (Tree.supports_cut h1) (Tree.supports_cut h2) hp₁
    ht ht ?_ (fun _ _ _ => Machine.AgreeNom.refl _ _ _)
  rw [Tree.cut_thrF, Tree.cut_thrF]
  exact Machine.AgreeNom.bind hE hI hW ha ha' hp₁ hd hd hag
    (fun _ _ _ => Machine.AgreeNom.refl _ _ _)

theorem RunChoice.of_agreeNom_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ b w, M.step b w ≠ some ∅)
    (hp : supp p ⊆ D) (ha : Supports (↑D : Set 𝔸) a) (ha' : Supports (↑D : Set 𝔸) a')
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a') p)
    (hag : M.AgreeNom D a a' p.1) :
    EquivRet M sem D (Tree.thrF a) (Tree.thrF a') p := by
  have hk : FunSupports (↑D : Set 𝔸) (Tree.ret : X → Tree (thrSigF 𝔸 Fml S).R X) :=
    fun π _ x => Tree.smul_ret π x
  have h := RunChoice.bind_thrF_of_agreeNom_runs hW hE hI hsem hnb hp ha ha' hk
    (by rw [Tree.bind_ret]; exact hv) (by rw [Tree.bind_ret]; exact hv') hag
  rwa [Tree.bind_ret, Tree.bind_ret] at h

end Pool
end SSA

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem RunChoice.poolEqAt
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (h : AgreeAtRuns r r' P)
    (hv : (scRuns T).ValidReg L r P) (hv' : (scRuns T).ValidReg L r' P) :
    PoolEqAtR r r' P := fun γ q hq D hD hp => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hp
  have h1 := hv γ q hq D hD hp
  have h2 := hv' γ q hq D hD hp
  rw [e] at h1 ⊢
  rw [e'] at h2 ⊢
  have agree := hag (Pool.ValidRuns.thrF_of_bind ha h1) (Pool.ValidRuns.thrF_of_bind ha' h2)
  have eq := Pool.RunChoice.bind_thrF_of_agreeNom_runs hW1 (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul (Model.mt_not_blocked hnb) hp ha ha' hk
    (h1.conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl))
    (h2.conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl)) agree
  exact ⟨⟨eq.1.shows, eq.1.stuck⟩, ⟨eq.2.shows, eq.2.stuck⟩⟩

end Ref
end SSA.Designated
