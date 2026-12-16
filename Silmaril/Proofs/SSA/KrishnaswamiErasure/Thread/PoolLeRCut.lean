module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCut.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_not_waits_act (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅) {a : S.Act} {w : W}
    (hne : M.step a w ≠ none) (D : Finset 𝔸) :
    ∃ B b w', M.ActStep a w B b w' ∧ Disjoint B D := by
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 hne
  have hOne : O.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hnb a w (by rw [hO, e])
  obtain ⟨o, ho⟩ := hOne
  obtain ⟨B, ⟨b, w'⟩, rfl, hdB⟩ := Res.exists_rep_disjoint o (D ∪ supp w)
  rw [← Res.mk_inter_supp] at ho
  exact ⟨B ∩ supp (b, w'), b, w', ⟨O, hO, ho, Finset.inter_subset_right,
      (hdB.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left⟩,
    (hdB.mono_right Finset.subset_union_left).mono_left Finset.inter_subset_left⟩

theorem proof_atEnd_of_dead {E : Env 𝔸 W Fml X} (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    (hd : (sys M sem E).Dead (D, σ, q)) (hF : FitsAt sem σ (E.part q) z)
    (hn : ¬ LFault M sem D σ) {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) : σ.AtEnd t := by
  have hw := waits_of_dead hd hF hn ht
  cases hw with
  | act hc hne hno =>
    obtain ⟨B, b, w', hact, hdB⟩ := proof_not_waits_act hnb hne D
    exact (hno B b w' hact hdB).elim
  | join hc _ =>
    subst hc
    exact ⟨_, p, _, ht, Tree.cut_thr _ _ _⟩
  | acquire hc _ =>
    subst hc
    exact ⟨_, p, _, ht, Tree.cut_thr _ _ _⟩

section Rename

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem proof_dead_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q' : E.Q} (hd : (sys M sem E).Dead (D₂, σ₂, q')) :
    (sys M sem E).Dead (D₂.map π.toEmbedding, π • σ₂, π • q') := by
  have hπ' : ∀ a ∈ G, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  refine (sys_smul (M := M) hE hsem hN hπ').dead (R := fun u v => v = stSmul π⁻¹ u)
    (u := (D₂.map π.toEmbedding, π • σ₂, π • q')) (v := (D₂, σ₂, q')) ?_ hd
  show (D₂, σ₂, q') = ((D₂.map π.toEmbedding).map π⁻¹.toEmbedding, π⁻¹ • π • σ₂, π⁻¹ • π • q')
  rw [inv_smul_smul, inv_smul_smul, Finset.map_map]
  congr 1
  ext a
  simp

theorem StuckAt.proof_of_reach_smul (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {Dp D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) (Dp, π • σ₂, π • q')) (hne : σ₂.pool.dom ≠ ∅)
    (hd : (sys M sem E).Dead (D₂, σ₂, q')) : StuckAt M sem E D σ q q' := by
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  obtain ⟨_, hr', rfl⟩ :=
    (sys_smul hE hsem hK.env hπ').reach (R := fun u v => v = stSmul π⁻¹ u) rfl hr
  have h1 : (sys M sem E).Reach (D.map π⁻¹.toEmbedding, π⁻¹ • σ, π⁻¹ • q)
      (Dp.map π⁻¹.toEmbedding, π⁻¹ • π • σ₂, π⁻¹ • π • q') := hr'
  rw [FinPerm.map_eq_of_fixes hπ', hK.pool π⁻¹ hπ', hK.state π⁻¹ hπ', inv_smul_smul,
    inv_smul_smul] at h1
  exact ⟨_, _, h1, hne, dead_names hW hE hsem (Known.reach hW h1 hK) hd⟩

theorem StuckAt.proof_rename (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {q' : E.Q}
    (h : StuckAt M sem E D σ q (π • q')) : StuckAt M sem E D σ q q' := by
  obtain ⟨D₂, σ₂, hr, hne, hd⟩ := h
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  have hr₂ : (sys M sem E).Reach (D, σ, q) (D₂, π • π⁻¹ • σ₂, π • q') := by
    rw [smul_inv_smul]
    exact hr
  have hd₂ : (sys M sem E).Dead (D₂.map π⁻¹.toEmbedding, π⁻¹ • σ₂, q') := by
    have h2 := proof_dead_smul hE hsem hK.env hπ' hd
    rwa [inv_smul_smul] at h2
  refine StuckAt.proof_of_reach_smul hW hE hsem hK hπ hr₂ ?_ hd₂
  rw [Cfg.smul_pool, FMap.smul_dom]
  exact fun e => hne (Finset.map_eq_empty.1 e)

end Rename

section Same

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_reach_end_of_dead (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hG : Sound M sem E (D, σ, q)) (h1 : σ.pool.dom = {t}) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q' : E.Q} (hr : (sys M sem E).Reach (D, σ, q) (D₂, σ₂, q'))
    (hd : (sys M sem E).Dead (D₂, σ₂, q')) :
    ∃ u₁, (segSys M sem E t).Reach (D, σ, q) u₁ ∧ u₁.2.1.AtEnd t ∧
      (sys M sem E).Reach u₁ (D₂, σ₂, q') := by
  rcases reach_seg (t := t) hr h1 with ⟨hseg, hone⟩ | h
  · have hok := (hG.reach hr).here
    obtain ⟨z, hFz⟩ := hok.fits
    have hone' : σ₂.pool.dom = {t} := hone
    obtain ⟨⟨c₂, p₂⟩, hc₂⟩ := Option.ne_none_iff_exists'.1
      ((σ₂.pool.hdom t).1 (by rw [hone']; exact Finset.mem_singleton_self t))
    exact ⟨_, hseg, proof_atEnd_of_dead hnb hd hFz hok.nofault hc₂, Sys.Reach.refl _⟩
  · exact h

theorem proof_stuck_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (h1 : σ.pool.dom = {t})
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ N s₁ o, M.AExitsTo (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) N s₁ o →
      M.AExitsTo (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) N s₁ o)
    (hG : Sound M sem E (D, σ, q)) {q' : E.Q} (hs : StuckAt M sem E D σ q q') :
    StuckAt M sem E D σ' q q' := by
  obtain ⟨D₂, σ₂, hr, hne, hd⟩ := hs
  obtain ⟨u₁, hseg, he, hr'⟩ := proof_reach_end_of_dead hnb hG h1 hr hd
  obtain ⟨π, Dp, hπ, hD, hK₁, hreach⟩ :=
    end_catch hW hE hI hsem hK ht hK' ht' hh hF₀ hf hex hseg he
  obtain ⟨π', Dp', hπ', -, -, hreach'⟩ :=
    catch_reach hW hE hsem hK.env (Dp := Dp) hD hK₁ hπ hr'
  exact StuckAt.proof_of_reach_smul hW hE hsem hK' hπ' (hreach.trans hreach') hne hd

end Same

section Bridge

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem ShowsStuckS.proof_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hv : ValidRuns M sem Post Sp D c p)
    (hc' : Supports (↑D : Set 𝔸) c') (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) :
    ShowsStuckS M sem Sp D c c' p := by
  intro E _ D' q t T o hD hS hSp hfit q' hs
  obtain ⟨z₀, hK, hK', ht, ht', hh, hF₀, hf, hN, hq⟩ := one_start hsem
    (hv.sup.mono (Finset.coe_subset.2 hD)) (hc'.mono (Finset.coe_subset.2 hD)) hS hfit
  exact proof_stuck_of_cut hW hE hI hsem hnb hK ht hK' ht' hh rfl hF₀ hf
    (fun N s₁ o => href.exits _ D' _ hD hN hq hf N s₁ o) (hv.valid hW hD hS hSp hfit).sound hs

end Bridge

end Pool

end SSA
