module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeNode.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem EndRel.proof_not_inr_inl {R : TEqRel 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G : Finset 𝔸} {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {x : X}
    {p : Part 𝔸 W Fml} : ¬ EndRel sem R Q Sp G (Sum.inr t) (Sum.inl x) p := by
  rintro (⟨y, e, -⟩ | ⟨t₁, t₂, k, v, κ, κ', -, e, -⟩)
  · exact Sum.inr_ne_inl e
  · exact Sum.inl_ne_inr e

namespace Machine

theorem proof_not_relHalf_cut_thr_ret
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop}
    (hρ : ∀ G t x h', ¬ ρ G (Sum.inr t) (Sum.inl x) h') (k : ThrKind.{u})
    (v : ThrKind.ArgF 𝔸 Fml k) (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) (x : X)
    (D : Finset 𝔸) (h : W) :
    ¬ M.RelHalf ρ D (Tree.cut (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
      (Tree.cut (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) h := by
  intro hr
  rw [Tree.cut_thr, Tree.cut_ret] at hr
  obtain ⟨B', x', e', -, hr'⟩ := hr.exits (Env.triv 𝔸 W) D PUnit.unit subset_rfl
    (Env.triv_named D) (Env.triv_supports _ _) (Env.triv_fits h _) ∅ ∅ _ h PUnit.unit
    (AExits.ret (E := Env.triv 𝔸 W) D _ h PUnit.unit) ∅
  obtain ⟨-, rfl, -⟩ := e'.of_ret
  exact hρ _ _ _ _ hr'

variable {Ψ : M.SegPred} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem proof_not_piSafe_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hg : ∀ p, ¬ gen (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p) :
    ¬ M.PiSafeRev sem Ψ gen Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  intro hs
  have hu := PiSafeRev.unfold hs
  have hn := hu.node D (Tree.fs 𝔸 (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)) p.1
    (by rw [Tree.cut_thr]; exact SegEnd.ret _ _ _)
  exact hg _ (hn.1 _ κ (Tree.fs_val hu.sup))

end Machine

namespace Pool

open Machine

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml} {R : Fml}
  {x : X}

theorem EquivSRev.proof_not_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p) :
    EquivSRev M sem Sp D (newlockN R fun ℓ => destroyN ℓ (Tree.ret x)) (Tree.ret x) p ∧
      (∀ (R' : TEqRel 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)),
        ¬ M.RelNom (fun G e e' h' => EndRel sem R' Q Sp G e e' (h', p.2)) D
          (Tree.cut (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)))
          (Tree.cut (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p.1) ∧
      ¬ M.AgreeNom D
          (Tree.cut (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)))
          (Tree.cut (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p.1 ∧
      ∀ Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml), ¬ M.TEqRev sem Q Sp D
        (newlockN R fun ℓ => destroyN ℓ (Tree.ret x)) (Tree.ret x) p := by
  have hrel : ∀ (R' : TEqRel 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)),
      ¬ M.RelNom (fun G e e' h' => EndRel sem R' Q Sp G e e' (h', p.2)) D
        (Tree.cut (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)))
        (Tree.cut (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p.1 := fun R' Q hr =>
    proof_not_relHalf_cut_thr_ret (ρ := fun G e e' h' => EndRel sem R' Q Sp G e e' (h', p.2))
      (fun _ _ _ _ => EndRel.proof_not_inr_inl) _ _ _ x D p.1 hr.left
  refine ⟨EquivSRev.newlock_destroy hW hE hsem hs hs', hrel, fun hag => ?_, fun Q ht =>
    hrel _ Q ht.unfold.seg⟩
  have hp1 : supp p.1 ⊆ D :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  have hr := (agreeNom_iff_relNom hE hI hW (Tree.supports_cut hs.supports)
    (Tree.supports_cut hs'.supports) hp1).1 hag
  exact proof_not_relHalf_cut_thr_ret (ρ := fun _ e e' _ => e = e')
    (fun _ _ _ _ e => Sum.inr_ne_inl e) _ _ _ x D p.1 hr.left

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_node_congr {S' : ActSig.{u}} {k : S'.Kind} {v v' : S'.Arg k}
    {κ κ' : S'.Ret k → Tree S'.R X} (hv : v = v') (hκ : ∀ r, κ r = κ' r) :
    Tree.node (R := S'.R) ⟨k, v⟩ κ = Tree.node (R := S'.R) ⟨k, v'⟩ κ' := by
  subst hv
  exact congrArg _ (funext hκ)

omit [Infinite 𝔸] in
theorem proof_supports_destroyN {s : Set 𝔸} {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} (hℓ : ℓ ∈ s)
    (hr : Supports s r) : Supports s (destroyN ℓ r) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .destroy) ℓ fun _ => r).trans ?_
  exact proof_node_congr (hπ ℓ hℓ) fun _ => hr π hπ

omit [Infinite 𝔸] in
theorem proof_supports_newlock_destroy {s : Set 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hR : Supports s R) (hr : Supports s r) :
    Supports s (newlockN R fun ℓ => destroyN ℓ r) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .newlock) R
    fun ℓ => destroyN ℓ r).trans ?_
  refine proof_node_congr (hR π hπ) fun ℓ => ?_
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .destroy) _ fun _ => r).trans ?_
  have e : ∀ a : 𝔸, π • (π⁻¹ • a) = a := fun a => smul_inv_smul π a
  exact proof_node_congr (e ℓ) fun _ => hr π hπ

theorem proof_safeD_newlock_destroy_ret (hP : Precise sem R) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem R)
    (hj : Join pR p₀ p) (hR : Supports (↑D : Set 𝔸) R)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D
      (newlockN R fun ℓ => destroyN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) p :=
  safeD_newlockRev (proof_supports_newlock_destroy hR hx) hP hm hj fun ℓ _ _ hj' =>
    safeD_destroyRev
      (proof_supports_destroyN (Finset.mem_coe.2 (Finset.mem_insert_self ℓ D))
        (hx.mono (Finset.coe_subset.2 (Finset.subset_insert ℓ D))))
      hj' fun _ _ _ _ =>
        safeD_retRev (hx.mono (Finset.coe_subset.2
          ((Finset.subset_insert ℓ D).trans Finset.subset_union_left))) trivial

omit [Infinite 𝔸] in
theorem proof_supports_acquireN {s : Set 𝔸} {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} (hℓ : ℓ ∈ s)
    (hr : Supports s r) : Supports s (acquireN ℓ r) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .acquire) ℓ fun _ => r).trans ?_
  exact proof_node_congr (hπ ℓ hℓ) fun _ => hr π hπ

omit [Infinite 𝔸] in
theorem proof_supports_releaseN {s : Set 𝔸} {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} (hℓ : ℓ ∈ s)
    (hr : Supports s r) : Supports s (releaseN ℓ r) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .release) ℓ fun _ => r).trans ?_
  exact proof_node_congr (hπ ℓ hℓ) fun _ => hr π hπ

theorem proof_safeD_acquire_release_ret {ℓ : 𝔸} (hP : Precise sem R) {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) (hℓ : ℓ ∈ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D
      (acquireN ℓ (releaseN ℓ (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))) p := by
  refine safeD_acquireRev (cl := LCell.full false R)
    (proof_supports_acquireN (Finset.mem_coe.2 hℓ) (proof_supports_releaseN (Finset.mem_coe.2 hℓ) hx)) rfl
    hfull fun pR hpR p₁ p' hj1 hj2 => ?_
  obtain ⟨p₀', h3, h4⟩ := join_assoc (join_comm hj1) hj2
  have hx' : Supports (↑(D ∪ supp pR) : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
    hx.mono (Finset.coe_subset.2 Finset.subset_union_left)
  exact safeD_releaseRev (cl := (LCell.full false R).setHeld true)
    (proof_supports_releaseN (Finset.mem_coe.2 (Finset.mem_union_left _ hℓ)) hx') rfl hP
    (join_comm h4) hpR (join_comm h3) fun _ _ => safeD_retRev hx' trivial

end Pool

end SSA
