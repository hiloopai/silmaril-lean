module

public import Silmaril.SSA.Refinement.Reorder.Principal.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Show

/-! Forgetting names, adapting Neel Krishnaswami’s `PoolValidForget`. See `NOTICES/KrishnaswamiSSA`. -/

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

variable {D s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p f pf : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hw he hs

theorem domain_forget (hc : Supports (↑D : Set 𝔸) c) (h : Domain M sem Sp (D ∪ s) c p) :
    Domain M sem Sp D c p := by
  refine ⟨hc, fun E _ B q t T o sub start tok fit => free_iff_no_lFault.mpr ?_⟩
  rintro ⟨K, σ, r⟩ path fault
  have init : MoreRel E B s (B, Cfg.one T t c p o, q) (B ∪ s, Cfg.one T t c p o, q) := by
    refine ⟨Finset.Subset.refl _, start.known (hc.mono sub), 1, fun _ _ => rfl, ?_⟩
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul]
  obtain ⟨_, run, _, kn, π, _, rfl⟩ := (more_sim hw he hs start.env s).reach init path
  have free := h.free E (B ∪ s) q t T o (Finset.union_subset_union_left sub)
    (start.mono Finset.subset_union_left) tok fit
  exact free_iff_no_lFault.mp free _ run (fault.rename he hw hs π s
    (fun _ _ _ ent => (Cfg.supports_thr kn.pool ent).2.1))

theorem forget (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (h : NoFault.LeS M sem Sp (D ∪ s) c c' p) : NoFault.LeS M sem Sp D c c' p := by
  refine ⟨domain_forget hw he hs hc h.left, domain_forget hw he hs hc' h.right, ?_⟩
  intro E _ B q t T o sub start tok fit
  have lower := start.known (hc.mono sub)
  have upper := start.known (hc'.mono sub)
  have ext : B ⊆ B ∪ s := Finset.subset_union_left
  have cmp := h.pool E (B ∪ s) q t T o (Finset.union_subset_union_left sub) (start.mono ext) tok fit
  have up := Shows.more hw he hs lower (Finset.Subset.refl _) ext
  have across := up.trans (Shows.of_pool cmp) (lower.mono ext)
  exact Shows.pool hw he hs (Shows.fewer hw he hs across ext) upper

end SSA.Refinement.Reorder.Proofs
