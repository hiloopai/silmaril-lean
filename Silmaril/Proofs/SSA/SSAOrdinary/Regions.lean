module

public import Silmaril.SSA.SSAOrdinary.Regions.Defs

/-! Exact edges and rederivation on the reachable dominator tree. -/

public section

namespace SSA.Ord.RegionProofs

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

theorem exact_jump (G : Prog P) (n : P.Node) {A : S.Ty} (y : P.LabName A) :
    ⟨A, y⟩ ∈ G.exactIface.flow.jump n ↔
      ∃ i, (G.blk n).Occ i ∧ P.jmpName n i = y := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨G.occRen n i, (G.occRen_range n _).mp ⟨i, rfl⟩, hi⟩
  · rintro ⟨i, hi, hy⟩
    obtain ⟨j, rfl⟩ := (G.occRen_range n i).mpr hi
    exact ⟨j, hy⟩

theorem fv_preserves_jumps (G : Prog P) (h : G.Exact) : G.fv.Exact := by
  intro n A i
  have hi := h n i
  have hh := (congrArg (Blk.Occ i) (G.fv_blk n)).mpr hi
  obtain ⟨j, hj, rfl⟩ := Blk.Occ_of_ren _ i _ _ hh
  exact hj

theorem reg_onDominators (G : Prog P) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (h : Flow.Rooted D) : Rgn.Eqv ((d.onDominators h).reg G) (d.reg G) := by
  have hd : P.Derives _ _ := ⟨d.rooted_reachPar h, d.exists_der_reachPar h⟩
  have hi := (Flow.exists_domTree (Iface.reach_reachKeep (P := P) (keep := keep))).choose_spec
  have ht := hd.domTree Iface.reach_reachKeep hi
  obtain ⟨e⟩ := hd.2
  exact (Iface.Der.reg_eqv Iface.reach_reachKeep ht.1 hd.1 _ e).trans
    (d.reg_eqv_reachPar h e).symm

theorem domRegion_eqv (β : SRgn S Γ L) : Rgn.Eqv β.domRegion.rgn β.rgn := by
  have e := Iface.Der.rgn_sreg β.blocks (β.blocksDer.onDominators β.rooted)
  exact (congrArg₂ Rgn.Eqv e.symm β.reg_blocksDer).mp
    (reg_onDominators β.blocks β.blocksDer β.rooted)

open LTm Tm

theorem tr_tmr (τ : Tmr S Γ L) : LEqv τ.rgn.tr τ.direct := by
  induction τ with
  | br => exact .refl _
  | abort v => exact Rgn.tr_abort v.tm
  | case v t u ht hu =>
    have h := C_pure v.tm (.case (.var .z) t.rgn.tr.wk₁ u.rgn.tr.wk₁)
    rw [case_wk₁_subst₁] at h
    exact h.trans (.case_congr (.refl _) ht hu)

theorem tr_strict (r : SRgn S Γ L) : LEqv r.rgn.tr r.direct := by
  induction r with
  | tmr N τ W ih =>
    exact .slet_congr (LEqv.cat_congr N (.refl _) (LEqv.whFix_congr ih)) (tr_tmr τ)
  | let_ v r ih =>
    exact ((C_pure v.tm _).trans (LEqv.let_beta _ _).symm).trans (.let_congr (.refl _) ih)
  | pop p v r ih =>
    exact ((C_pure (.pop p v.tm) _).trans (LEqv.let_beta _ _).symm).trans (.let_congr (.refl _) ih)
  | eop f v r ih =>
    have h := Cren_up_pure (ε := .imp) v.tm (Ren.id _) (LTm.op f (.var .z) r.rgn.tr.wk₁)
    rw [op_wk₁_subst₁, Tm.ren_id] at h
    exact h.trans (.op_congr f (.refl _) ih)
  | letpair v r ih =>
    have h := C_pure v.tm (LTm.letpair (.var .z) (r.rgn.tr.ren Ren.wk.lift.lift))
    rw [letpair_wk_subst₁] at h
    exact h.trans (.letpair_congr (.refl _) ih)

end SSA.Ord.RegionProofs
