module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawNewlock.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem proof_nd_sreachRev {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ (newlockN R fun ℓ => destroyN ℓ r) p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) := by
  obtain ⟨z, hF⟩ := hF
  obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hs.unfold.newlock R _ rfl
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ T.lk.dom)
  have hl : T.lk.val ℓ = none :=
    FMap.not_mem_dom_iff.1 fun h => hℓ (Finset.mem_union_right _ h)
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by
    have hc : z.2.2.1.val ℓ = (T.lk.val ℓ).map fun e => LCell.full e.2.isHeld e.1 :=
      hF.agree.cells ℓ
    rw [hl] at hc
    exact hc)
  have ht : (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X).pool.val t =
      some (newlockN R fun ℓ => destroyN ℓ r, p) := FMap.val_single_self _ _
  obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hF.prod ht
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p₁, hj', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  have hstep1 := Step.newlock (M := M) (g := E.part q) ht
    (TAct.newlock (sem := sem) (T := T) ℓ R pR hP hl hpR hj hj')
  have e1 := EStep.mk (D := D) hF hstep1 (Finset.disjoint_singleton_left.2 fun h =>
    hℓ (Finset.mem_union_left _ h))
  obtain ⟨z₁, hF₁⟩ := hstep1.fits ⟨z, hF⟩
  rw [show (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X) =
    ⟨T, FMap.single t (newlockN R fun ℓ => destroyN ℓ r, p), tokOne t o, FMap.empty, emp⟩ from rfl,
    one_setThr] at hF₁ e1
  have hstep2 := Step.destroy (M := M) (g := E.part q)
    (σ := (⟨T.lkIns ℓ (R, .free pR), FMap.single t (destroyN ℓ r, p₁), tokOne t o, FMap.empty,
      emp⟩ :
      Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _)
    (TAct.destroy (sem := sem) ℓ R pR hj' (FMap.val_insert_self _ _ _) (join_comm hj))
  have e2 := EStep.mk (D := D ∪ {ℓ} ∪ supp z.1) hF₁ hstep2 (Finset.disjoint_empty_left _)
  rw [one_setThr, Tbl.lkDel_lkIns hl] at e2
  exact ⟨_, Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)),
    (Relation.ReflTransGen.single e1).tail e2⟩

theorem EquivSRev.proof_newlock_destroy (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivSRev M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p := by
  refine ⟨⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩,
    ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩⟩
  · exact PoolLe.of_isim nd_isim (fun _ _ _ h => h.same)
      (NDRel.start (E := E) (t := t) (R := R) (r := r) (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty)
        (rest := emp) (q := q) (Finset.Subset.refl D₁))
  · obtain ⟨D₂, hD₂, hr⟩ := proof_nd_sreachRev (D := D₁) hs (fits_one_iff.1 hF)
    exact PoolLe.of_sreach hW hE hsem
      (hSt.known (hs'.supports.mono (Finset.coe_subset.2 hD)))
      (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD))) hD₂ hr

end Pool

end SSA
