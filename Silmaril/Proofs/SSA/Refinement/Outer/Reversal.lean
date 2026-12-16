module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Thms

/-!
Extracting a terminating base representative. The first proof adapts
Krishnaswami’s `DetU.of_ends` from `SC/Thread/UnitPred`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Refinement.Outer

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c d : Tree (thrSigF 𝔸 Fml S).R X}

variable (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
  (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)

namespace Proofs

include hW hE hI hP in
theorem cut_representation
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) :
    M.psiDet X D (Tree.exits c) p.1 ∧
      M.AgreeNom D (Tree.cut c) (Tree.cut (Tree.thrF (𝔸 := 𝔸) (Fml := Fml) (Tree.exits c))) p.1 := by
  have hc := hs.supports
  have hcc := Tree.supports_cut (𝔸 := 𝔸) hc
  have hun : FunSupports (↑D : Set 𝔸) (Tree.unEnd : Tree.End 𝔸 Fml S X → Tree S.R X) :=
    Tree.funSupports_unEnd _
  constructor
  · -- `Ψ_det` of the first segment with its exits as results
    refine Machine.psiDet_bind hE hI hW hP hcc hun hΨ fun D' z h' hx => ?_
    obtain ⟨x, rfl, -⟩ := he D' z h' hx
    exact Machine.psiDet_ret D' x h'
  · -- the two first segments agree along frames
    rw [Tree.cut_thrF, Tree.exits, Tree.bind_assoc]
    have h1 : M.AgreeNom D (Tree.bind (Tree.cut c) Tree.ret)
        (Tree.bind (Tree.cut c) fun e =>
          Tree.bind (Tree.unEnd e) fun x => Tree.ret (Sum.inl x)) p.1 := by
      refine Machine.AgreeNom.bind hE hI hW hcc hcc hp (fun π _ e => Tree.smul_ret π e)
        (fun π hπ e => ?_) (Machine.AgreeNom.refl _ _ _) fun e h' hx => ?_
      · rw [Tree.smul_bind, hun π hπ]
        congr 1
        funext x
        rw [Tree.smul_ret, Sum.smul_inl, smul_inv_smul]
      · obtain ⟨E, _, D₁, q, B, N, q', hD₁, hN, hq, hfit, hex⟩ := hx
        obtain ⟨D', h₁, hend, -, -⟩ := Machine.AExits.segEnd hI hW hP hex
          ⟨hN, hcc.mono (Finset.coe_subset.2 hD₁), hp.trans hD₁, hq⟩ hD₁ hcc
          (Machine.psiDet_safe hΨ) (join_emp p.1)
        obtain ⟨x, rfl, -⟩ := he D' e h₁ hend
        simp only [Tree.unEnd, Sum.elim_inl, Tree.ret_bind]
        exact Machine.AgreeNom.refl _ _ _
    rwa [Tree.bind_ret] at h1

include hW hE hP in
theorem exits_terminates (hc : Supports (↑D : Set 𝔸) c)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1)
    (nf : ¬ M.Faults (Tree.cut c) p.1) (nd : ¬ M.Diverges (Tree.cut c) p.1) :
    ¬ M.Diverges (Tree.exits c) p.1 := by
  intro div
  rcases Machine.Diverges.of_bind hE (Tree.supports_cut hc) div D with h | ⟨B, z, w, ex, dis, hz⟩
  · exact nd h
  obtain ⟨π, D', y, h', _, seg, eq, _⟩ :=
    Machine.Exits.segEnd_perm hE hW hP (Tree.supports_cut hc) nf (join_emp _) ex subset_rfl dis
  obtain ⟨v, rfl, _⟩ := he D' y h' seg
  rw [← eq, Sum.smul_inl] at hz
  exact M.not_diverges_ret hz

include hW hE hI hP hsem h0 in
theorem reverse (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (det : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (ends : M.EndsIn (fun _ => Set.univ) D c p.1) (nd : ¬ M.Diverges (Tree.cut c) p.1)
    (le : NoFault.LeS M sem Sp D d c p) : NoFault.LeS M sem Sp D c d p := by
  obtain ⟨single, agree⟩ := cut_representation hW hE hI hP hp hs det ends
  have hb := Pool.safeD_thrF_exits hs ends
  have forward := NoFault.of_observations
    (TypedEndpoints.order_of_cut hW hE hI hsem h0 hs hb (Machine.agreeNom_iff.mp agree).1)
  have acts : Machine.Acts M.PersAct (Tree.exits c) :=
    (Machine.acts_true _).mono (fun a _ => hP a)
  have total := DeterministicPools.total_of_progress (sem := sem) (Sp := Sp) hW acts h0
    (Tree.supports_exits hs.supports) (Machine.psiDet_safe single)
    (exits_terminates hW hE hP hs.supports ends (Machine.psiDet_safe det) nd)
  exact forward.trans (DeterministicPools.rigid hW acts hE hI hsem single total (le.trans forward))

end Proofs

end SSA.Refinement.Outer
