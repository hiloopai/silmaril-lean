module

public import Silmaril.SSA.SeparationComparison.Havoc.Defs

/-! New exchange arguments for Neel Krishnaswami's (A5). A local
step can cross a gain of resources when it releases no room.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {M : Machine A S W} {T : Type} {V : T → Type} [∀ t, Nominal A (V t)]
  {t : T} {Q : Fam A (V t) W} {a : (ghostSig A S V W).Act}
  {n : Finset A} {h : W}

private theorem inhale_first (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (loc : (M.withGhostT V).LocalAct a) (ha : supp a ⊆ n) (hq : supp Q ⊆ n)
    {w : W} (ok : (M.withGhostT V).step a w ≠ none) :
    (M.withGhostT V).CommAt (inhA S t Q) a n w := by
  intro B (x : V t) w' C y u O P eo mx bx bd ep my cy cd
  simp only [Finset.disjoint_union_right] at bd cd
  rw [withGhostT_step_inhale] at eo
  obtain rfl := Option.some.inj eo
  obtain ⟨p, hp, j, eb⟩ := inhaleSet_mk w1 mx bx
    (Finset.disjoint_union_right.mpr ⟨bd.1.2, bd.1.1.mono_right hq⟩)
  obtain ⟨v, k⟩ := loc.frame ok j ep my cy cd.2 cd.1.2
  obtain ⟨P', ep', my'⟩ := loc.persAct.move ok j ep my cy cd.2 cd.1.2 k
    (join_emp w) (join_emp v) (by rw [supp_emp]; simp)
  have dis : Disjoint B (supp (𝔸 := A) (y, v)) := by
    apply Finset.disjoint_left.mpr
    intro l hl hv
    have hd : l ∉ C := Finset.disjoint_left.mp cd.1.1.1.1.2.symm hl
    have he := withGhostT_noInvent i w1 a w P' ep' _ my'
    rw [Res.supp_mk] at he
    rcases Finset.mem_union.mp (he (Finset.mem_sdiff.mpr ⟨hv, hd⟩)) with e | e
    · exact Finset.disjoint_left.mp bd.1.1 hl (ha e)
    · exact Finset.disjoint_left.mp bd.1.2 hl e
  rw [supp_prod, Finset.disjoint_union_right] at dis
  refine ⟨v, P', _, ep', my', withGhostT_step_inhale Q v, ?_, dis.1, ?_, ?_⟩
  · exact ⟨x, p, u, hp, k, eb ▸ dis.2, by rw [eb]; rfl⟩
  · change B ⊆ supp (𝔸 := A) (x, u)
    rw [eb, supp_prod, supp_prod, w1 _ _ _ k]
    exact Finset.sdiff_subset.trans (Finset.union_subset_union subset_rfl Finset.subset_union_right)
  · rw [supp_prod, w1 _ _ _ k, ← Finset.union_assoc] at cy
    rw [w1 _ _ _ j, Finset.disjoint_union_right] at cd
    rw [supp_prod]
    exact fun l hl => (Finset.mem_union.mp (cy hl)).resolve_right (Finset.disjoint_left.mp cd.1.2.2 hl)

private theorem inhale_last (w1 : NomSepAlg.W1 A W)
    (loc : (M.withGhostT V).LocalAct a) (nr : NoRelease (M.withGhostT V) a)
    (hq : supp Q ⊆ n) (w : W) :
    (M.withGhostT V).CommAt a (inhA S t Q) n w := by
  intro B x w' C (y : V t) u O P eo mx bx bd ep my cy cd
  simp only [Finset.disjoint_union_right] at bd cd
  rw [withGhostT_step_inhale] at ep
  obtain rfl := Option.some.inj ep
  obtain ⟨p, hp, j, ec⟩ := inhaleSet_mk w1 my cy
    (Finset.disjoint_union_right.mpr ⟨cd.1.2, cd.1.1.1.1.1.mono_right hq⟩)
  obtain ⟨v, k⟩ := nr (step_op_iff.mpr ⟨_, _, eo, mx, bx, bd.2, bd.1.2, rfl⟩) ⟨u, j⟩
  have dis : Disjoint B (supp (𝔸 := A) (y, p)) := by
    apply Finset.disjoint_left.mpr
    intro l hl hs
    have hn := Finset.disjoint_left.mp (bd.1.1.mono_right hq) hl
    exact Finset.disjoint_left.mp cd.1.1.1.1.2.symm hl (ec.symm ▸ Finset.mem_sdiff.mpr ⟨hs, hn⟩)
  rw [supp_prod, Finset.disjoint_union_right] at dis
  obtain ⟨O', eo', mx'⟩ := loc.persAct.move (by rw [eo]; exact Option.some_ne_none _) (join_emp w)
    eo mx bx bd.2 bd.1.2 (join_emp w') k j dis.2
  refine ⟨v, _, O', withGhostT_step_inhale Q w, ?_, eo', mx', dis.1, ?_, ?_⟩
  · exact ⟨y, p, v, hp, k, ec ▸ cd.1.1.2, by rw [ec]; rfl⟩
  · rw [supp_prod, w1 _ _ _ j]
    rw [supp_prod] at bx
    exact bx.trans (Finset.union_subset_union subset_rfl Finset.subset_union_left)
  · change C ⊆ supp (𝔸 := A) (y, v)
    rw [ec, supp_prod, supp_prod, w1 _ _ _ k]
    exact Finset.sdiff_subset.trans (Finset.union_subset_union subset_rfl Finset.subset_union_right)

theorem inhale_exchange (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (loc : (M.withGhostT V).LocalAct a) (nr : NoRelease (M.withGhostT V) a)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n)
    (ok : (M.withGhostT V).step a h ≠ none) :
    (M.withGhostT V).AgreeNom n
      (two (inhA S t Q) a (fun _ x => x)) (two a (inhA S t Q) (fun x _ => x)) h := by
  have hi := withGhostT_noInvent (El := V) i w1
  have pers := withGhostT_persAct_inhale (M₀ := M) w1 Q
  have hn : supp (𝔸 := A) (inhA S t Q) ⊆ n := by rw [ActSig.supp_act]; exact hq
  have h0 : (M.withGhostT V).step (inhA S t Q) h ≠ none := by
    rw [withGhostT_step_inhale]
    exact Option.some_ne_none _
  apply agreeNom_iff.mpr
  constructor
  · refine refNom_two_delay hi w1 (fun _ _ _ => rfl) hn ha hh pers loc.persAct h0 ok
      (fun _ _ j => inhale_first i w1 loc ha hq (loc.safe ok j)) ?_
    intro g w B x u k j s j'
    obtain ⟨_, _, jp, _⟩ := inhale_step_part w1 j s j'
    exact room_of_join jp
  · refine refNom_two_delay hi w1 (fun _ _ _ => rfl) ha hn hh loc.persAct pers ok h0
      (fun _ w _ => inhale_last w1 loc nr hq w) ?_
    intro g w B x u k j s j' g' fit
    exact nr (loc.persAct.step_move w1 ok j s j' (join_emp h) (join_emp k)
      (by rw [NomSepAlg.supp_emp]; simp)) fit

end SSA.SeparationComparison.Proofs
