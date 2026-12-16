module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Step
import Silmaril.Proofs.SSA.Refinement.Reorder.Front

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolAdvanceRun.lean`.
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

@[expose] def Ahead (M : Machine 𝔸 S W) (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (sem : Fml → Set (Part 𝔸 W Fml)) (D B₀ : Finset 𝔸) (s : 𝔸) (k₀ : S.Kind) (v₀ : S.Arg k₀)
    (b₀ : S.Ret k₀) (h' : W) (c' : Tree (thrSigF 𝔸 Fml S).R X) (σ₂ : Cfg 𝔸 S W Fml X)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)) : Prop :=
  u.2.2.1 = σ₂ ∧ ∃ x, FreshRel (E.idle S sem) D B₀ u x ∧ Free M sem (E.idle S sem) x ∧
    AdvR M E s k₀ v₀ B₀ b₀ h' c' x v

variable [MulAction (FinPerm 𝔸) E.Q]

theorem ahead_state {D B₀ : Finset 𝔸} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} {σ₂ : Cfg 𝔸 S W Fml X}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : Ahead M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂ u v) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2.2.2 = π • u.2.2.2.2 := by
  obtain ⟨-, x, ⟨-, -, π, hπ, -, rfl⟩, -, hadv⟩ := h
  exact ⟨π, hπ, hadv.same.2⟩

theorem adv_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D B₀ : Finset 𝔸} (hN : E.Named D) {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} (hL : M.LocalAct ⟨k₀, v₀⟩)
    {σ₂ : Cfg 𝔸 S W Fml X} (hout : ∀ a, σ₂.out.val a = none) :
    Sys.Sim (W3 M sem E).alone (W3 M sem E).alone (Ahead M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂) := by
  have hNi : (E.idle S sem).Named D := hN.idle hsem
  have hfs : Sys.Sim (W3 M sem E).alone (W3 M sem E).alone (FreshRel (E.idle S sem) D B₀) :=
    fresh_sim hW hE hsem hNi B₀
  refine ⟨?_, ?_, ?_⟩
  · rintro u v u' ⟨e, x, hfr, hGx, hadv⟩ hs
    obtain ⟨x', hsx, hfr'⟩ := hfs.step u x u' hfr hs
    obtain ⟨F, -, hFB, ex, hKx⟩ := hfr.known hNi
    obtain ⟨F', -, hFB', ex', hKx'⟩ := hfr'.known hNi
    obtain ⟨v', hsv, hadv'⟩ := advance_step hW hL hP hadv
      (hKx.mono (by rw [ex]; exact Finset.subset_union_left)).pool hGx.now
      (fun z hz => hFB.symm.mono_right (hKx.whole_sub hsem hz))
      (fun z hz => hFB'.symm.mono_right (hKx'.whole_sub hsem hz))
      (fun B hB _ => hB.mono_right (by rw [ex]; exact Finset.subset_union_right)) hsx
    exact ⟨v', hsv, (alone_tr_keeps (by rw [e]; exact hout) (Or.inl hs)).1.trans e, x', hfr',
      hGx.reach (Sys.Reach.step hsx),
      hadv'⟩
  · rintro u v acc u' ⟨e, x, hfr, hGx, hadv⟩ hm
    obtain ⟨acc', x', hmx, hacc, hfr'⟩ := hfs.move u x acc u' hfr hm
    obtain ⟨F, -, hFB, ex, hKx⟩ := hfr.known hNi
    obtain ⟨F', -, hFB', ex', hKx'⟩ := hfr'.known hNi
    obtain ⟨v', hmv, hadv'⟩ := hadv.move hW hL hN.known
      (fun z hz => hFB.symm.mono_right (hKx.whole_sub hsem hz))
      (fun z hz => hFB'.symm.mono_right (hKx'.whole_sub hsem hz))
      (fun B hB _ => hB.mono_right (by rw [ex]; exact Finset.subset_union_right)) hmx
    exact ⟨acc', v', hmv, hacc,
      (alone_tr_keeps (by rw [e]; exact hout) (Or.inr ⟨acc, hm⟩)).1.trans e, x', hfr',
      hGx.reach (Sys.Reach.move hmx),
      hadv'⟩
  · rintro u v ⟨e, x, hfr, hGx, hadv⟩ hb
    have hbx := hfs.bot u x hfr hb
    have e' : v.2.1 = x.2.1 := hadv.same.1
    show v.2.1.AtBot
    rw [e']
    exact hbx

section Front

variable {D : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p g₁ : Part 𝔸 W Fml}

theorem advance_none (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Fits sem σ (E.part q) ∧ Free M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D)
    (hK₁ : Known (E.idle S sem) D σ₁ (σ₂, g₁, q)) (hG₁ : Free M sem (E.idle S sem) (D, σ₁, σ₂, g₁, q))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅) :
    ∃ (B₀ : Finset 𝔸) (b₀ : S.Ret k₀) (h' : W) (D' : Finset 𝔸) (ga : Part 𝔸 W Fml),
      SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧
      JRel sem E (D', σ.setThr s (κ b₀) (h', p.2), q)
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) ∧
      Ahead M E sem D B₀ s k₀ v₀ b₀ h' (κ b₀) σ₂ (D, σ₁, (σ₂, g₁, q))
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) := by
  obtain ⟨z, hF⟩ := hG.1
  obtain ⟨e, he, hpe⟩ := Cfg.take_thr hF.prod hs
  have hbase := base_ok hG.2.now hs
  have hnf := (hbase emp p.1 (join_emp p.1)).1
  obtain ⟨hne, hout⟩ := hbase e.1 z.1 hpe.1
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 hne
  have hOne : O ≠ ∅ := fun e₀ => htot e.1 z.1 hpe.1 (hO.trans (congrArg some e₀))
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hOne
  obtain ⟨B, ⟨b, w'⟩, rfl, hBd⟩ := Res.exists_rep_disjoint o (D ∪ supp z.1)
  have hBD : Disjoint (B ∩ supp (b, w')) D :=
    (hBd.mono_right Finset.subset_union_left).mono_left Finset.inter_subset_left
  have hact : M.ActStep ⟨k₀, v₀⟩ z.1 (B ∩ supp (b, w')) b w' :=
    ⟨O, hO, by rw [Res.mk_inter_supp]; exact ho, Finset.inter_subset_right,
      (hBd.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left⟩
  obtain ⟨h', hj'⟩ := hout _ b w' hact hBD
  have hvD : supp v₀ ⊆ D := supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S)
    (k := Sum.inl k₀) (v := v₀) (Tree.supports_node_act (Cfg.supports_thr hK.pool hs).2.1))
  have hLO : M.LOut k₀ v₀ p.1 (B ∩ supp (b, w')) b h' :=
    ⟨hnf, hBD.mono_right hvD, e.1, z.1, w', hpe.1, hact, hj'⟩
  obtain ⟨D', ga, hstep, hJ, hadv⟩ := adv_setup hW hI hsem hL hK hG hs hsp hs₂ hs₁ hk₁
    hout₂ hside hg₁ hids hLO hBD
  refine ⟨_, b, h', D', ga, hstep, hJ, rfl, (D ∪ B ∩ supp (b, w'), σ₁, (σ₂, g₁, q)),
    ⟨Finset.Subset.refl _, hK₁, 1, fun _ _ => rfl, ?_, ?_⟩, hG₁.more Finset.subset_union_left,
    hadv _ Finset.subset_union_left⟩
  · rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl)]
    exact hBD.symm
  · rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl), one_smul, one_smul]

end Front

end SSA.Refinement.Reorder.Proofs
