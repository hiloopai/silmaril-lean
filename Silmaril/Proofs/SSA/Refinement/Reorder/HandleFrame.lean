module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms

/-! Adapted from Neel Krishnaswami’s `PoolLawDetach` at `dc292323`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Handles

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

open LocalOutcomes

-- Only the resources required by the current node are needed. In the
-- release case precision comes from the fitting table, not the node.
omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem unframe {D₀ : Finset 𝔸} {o : Option Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    {T T₁ : Tbl 𝔸 W Fml} {p p₀ p₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hs₀ : ∀ l f, c = Tree.node l f → Permitted M sem D₀ o p₀ l)
    (good : T.Good sem) (hn : NodeOf c l B N c') (hact : TAct sem T p l T₁ p₁)
    (hj : Join p₀ (hdl W a Q) p) :
    ∃ p₁', TAct sem T p₀ l T₁ p₁' ∧ Join p₁' (hdl W a Q) p₁ := by
  have hp₀ : p₀.2.1.val a = none := not_mem_of_join_hdl hj
  cases hn with
  | @join b κ pq =>
    obtain ⟨Qf, y₀, hy₀⟩ := hs₀ _ _ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', x, hjb, hb, hjb', rfl⟩ := hact.join_inv
    obtain ⟨x₀, h1, h2⟩ := join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjb'
    exact ⟨p₁', .join b Q' pq h2 hb h3, h4⟩
  | @detach b κ =>
    obtain ⟨Qf, y₀, hy₀, -⟩ := hs₀ _ _ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', e, hjb, hQ', hb, he, rfl⟩ := hact.detach_inv
    obtain ⟨x₀, h1, h2⟩ := join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    exact ⟨x₀, .detach b Q' e h2 hQ' hb he, h1⟩
  | @newlock R κ ℓ pR =>
    obtain ⟨hP, pR₀, x₀', hpR₀, hx₀⟩ := hs₀ _ _ rfl
    obtain ⟨x, -, hl, hpR, hjn, hjn', rfl⟩ := hact.newlock_inv
    obtain rfl : pR = pR₀ := hP p pR pR₀ hpR hpR₀ (Sub.of_join_left hjn)
      (Sub.trans (Sub.of_join_left hx₀) (Sub.of_join_left hj))
    have hpRa : pR.2.1.val a = none := hdl_none_of_sub (Sub.of_join_left hx₀) hp₀
    obtain ⟨x₀, h1, h2⟩ := join_split_hdl hjn hj hpRa
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjn'
    exact ⟨p₁', .newlock ℓ R pR hP hl hpR h2 h3, h4⟩
  | @acquire ℓ κ r =>
    obtain ⟨cl, y, y₁, hh, hja, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨y₀, h1, h2⟩ := join_hdl_left hja hj rfl
    obtain ⟨y₁₀, h3, h4⟩ := join_xchg h1 hj₁
    obtain ⟨p₁', h5, h6⟩ := join_xchg h4 hj'
    exact ⟨p₁', .acquire ℓ cl r hh h2 hl h3 h5, h6⟩
  | @release ℓ κ pR =>
    obtain ⟨cl₀, y₀', pR₀, y₁₀', -, hjc₀, hpR₀, hjr₀⟩ := hs₀ _ _ rfl
    obtain ⟨cl, y, y₁, hh, hjr, hl, hpR, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hjr)
    have hfml : cl₀.fml = cl.fml :=
      (cell_sub_fml (Sub.trans (Sub.of_join_right hjc₀) (Sub.of_join_left hj)) hcz).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjr) hcz).1
    rw [hfml] at hpR₀
    have hP : Precise sem cl.fml := good.precise ℓ _ hl
    obtain rfl : pR = pR₀ := hP p pR pR₀ hpR hpR₀
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hjr))
      (Sub.trans (Sub.of_join_left hjr₀)
        (Sub.trans (Sub.of_join_left hjc₀) (Sub.of_join_left hj)))
    have hpRa : pR.2.1.val a = none :=
      hdl_none_of_sub (Sub.trans (Sub.of_join_left hjr₀) (Sub.of_join_left hjc₀)) hp₀
    obtain ⟨y₀, h1, h2⟩ := join_hdl_left hjr hj rfl
    obtain ⟨y₁₀, h3, h4⟩ := join_split_hdl hj₀ h1 hpRa
    obtain ⟨p₁', h5, h6⟩ := join_xchg h3 hj'
    exact ⟨p₁', .release ℓ cl pR hh h2 hl hpR h4 h5, h6⟩
  | @destroy ℓ κ r =>
    obtain ⟨R, y, hjd, hl, hjd', rfl⟩ := hact.destroy_inv
    obtain ⟨y₀, h1, h2⟩ := join_hdl_left hjd hj rfl
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjd'
    exact ⟨p₁', .destroy ℓ R r h2 hl h3, h4⟩

end SSA.Refinement.Reorder.Proofs.Handles
