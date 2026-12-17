module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRBind.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffRBind.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W}
variable {X : Type u} [Nominal 𝔸 X]

theorem DetR.proof_nbR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ a w, M.step a w ≠ some ∅) {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : DetR M sem D c p) :
    NbR M sem (fun _ => ∅) D c p := by
  induction h with
  | thr c₀ hD _ _ hle =>
    have h1 := NbR.of_leR hle (NbR.thrF hW hnb hle.valid')
    rw [← Finset.union_eq_right.2 hD] at h1
    exact NbR.forget hW hE hsem hc h1
  | seq u κ Mid hD hκ hsd hv _ _ hle ihu ihk =>
    have h1 : NbR M sem (fun _ => ∅) _ (Tree.bind u κ) _ :=
      NbR.bind hW hM hE hI hsem hκ hsd (ValidRuns.names hW hv) (ihu hv.sup)
        (fun D' z r hDD hz hm => ihk D' z r hDD hz hm.2 ⟨D', subset_rfl, hm.1⟩
          (hκ.apply_of (hsd.trans hDD)
            (supports_iff_supp.2 (Machine.supported_ret_subset hz))))
        hle.valid'
    have h2 := NbR.of_leR hle h1
    rw [← Finset.union_eq_right.2 hD] at h2
    exact NbR.forget hW hE hsem hc h2
  | loop b J a hD hJ hb hsd hv _ ha hm hle ih =>
    have h1 : NbR M sem (fun _ => ∅) _ (Tree.dagger b a) _ :=
      NbR.dagger hW hM hE hI hsem hJ hb hv
        (fun D' a' r hs ha' hm' => ih D' a' r hs ha' hm'
          (hb.apply_of hs (supports_iff_supp.2 (Machine.supported_ret_subset ha'))))
        hsd ha hm
    have h2 := NbR.of_leR hle h1
    rw [← Finset.union_eq_right.2 hD] at h2
    exact NbR.forget hW hE hsem hc h2

end SSA.V4b3f8f5b.SC.Pool
