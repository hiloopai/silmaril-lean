module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruOrder.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

section RetLe

variable [MulAction (FinPerm 𝔸) E.Q]

theorem ShLe.ret_done (G D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (y : X) (r : Part 𝔸 W Fml)
    (o : Option Fml) (q : E.Q) :
    ShLeB387 M sem E G (D, Cfg.one T t (Tree.ret y) r o, q) (D, Cfg.done T t y r o, q) := by
  refine ShLeB387.of_lead
    (R := fun u v => ∃ T' : Tbl 𝔸 W Fml, u.2.1 = Cfg.one T' t (Tree.ret y) r o ∧
      v = (u.1, Cfg.done T' t y r o, u.2.2))
    (Sw := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) ⟨?_, ?_, ?_⟩ ?_ ?_ ⟨T, rfl, rfl⟩
  · rintro ⟨D, σ, q⟩ _ u' ⟨T', hσ, rfl⟩ hs
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) r o := hσ
    have hs' : EStep M sem E.part (D, Cfg.one T' t (Tree.ret y) r o, q) u' := hs
    cases hs' with
    | @mk _ _ σ₂ _ s B N z hFz hst hd =>
      have hmem : s ∈ ({t} : Finset 𝔸) := hst.mem_pool
      obtain rfl := Finset.mem_singleton.1 hmem
      obtain ⟨-, rfl, rfl⟩ := hst.ret_inv (FMap.val_single_self _ _)
      exact ⟨Finset.subset_union_left.trans Finset.subset_union_left, rfl⟩
  · rintro ⟨D, σ, q⟩ _ b u' ⟨T', hσ, rfl⟩ hm
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) r o := hσ
    have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l b q')
        (D, Cfg.one T' t (Tree.ret y) r o, q) u' := hm
    cases hm' with
    | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit hd =>
      have hst : Step M sem (Cfg.one T' t (Tree.ret y) r o) (E.part q) t ∅ ∅
          (Cfg.done T' t y r o) := Step.ret (FMap.val_single_self _ _)
      obtain ⟨z', hFz', hz'⟩ := hst.fitsAt_fst hF fun k v κ p h =>
        Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj
          ((FMap.val_single_self t (Tree.ret y, r)).symm.trans h))).1
      have hdom : (Cfg.done T' t y r o : Cfg 𝔸 S W Fml X).pool.dom ∪
          (Cfg.done T' t y r o : Cfg 𝔸 S W Fml X).out.dom =
          (Cfg.one T' t (Tree.ret y) r o : Cfg 𝔸 S W Fml X).pool.dom ∪
            (Cfg.one T' t (Tree.ret y) r o : Cfg 𝔸 S W Fml X).out.dom := by
        simp [Cfg.done, Cfg.one, Cfg.dropThr, Cfg.putOut, FMap.dom_erase]
      obtain ⟨T₁, hσ', hmv'⟩ : ∃ T₁ : Tbl 𝔸 W Fml, σ' = Cfg.one T₁ t (Tree.ret y) r o ∧
          Move sem (Cfg.done T' t y r o) (E.part q) l (Cfg.done T₁ t y r o) (E.part q') := by
        cases hmv with
        | quiet h => exact ⟨T', rfl, Move.quiet h⟩
        | node hEA hdis =>
          exact ⟨_, rfl, Move.node (σ := Cfg.done T' t y r o) hEA (by rw [hdom]; exact hdis)⟩
        | cont ho _ _ => cases ho
      subst hσ'
      have hst₁ : Step M sem (Cfg.one T₁ t (Tree.ret y) r o) (E.part q') t ∅ ∅
          (Cfg.done T₁ t y r o) := Step.ret (FMap.val_single_self _ _)
      have hmove := EMove.mk (D := D) (mv := fun q B N l q' => E.move q B N l b q') hFz' hmE hmv'
        (hst₁.fits hfit) (by rw [hz']; exact hd)
      rw [hz'] at hmove
      exact ⟨b, _, hmove, id, T₁, rfl, rfl⟩
  · rintro ⟨D, σ, q⟩ _ ⟨T', hσ, rfl⟩ ⟨s, p, hs⟩
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) r o := hσ
    have hs' : (FMap.single t ((Tree.ret y : Tree (thrSigF 𝔸 Fml S).R X), r)).val s =
        some (⊥, p) := hs
    by_cases hst : s = t
    · subst hst
      rw [FMap.val_single_self] at hs'
      exact Tree.bot_ne_ret y (Prod.mk.inj (Option.some.inj hs')).1.symm
    · rw [FMap.val_single_of_ne hst] at hs'
      cases hs'
  · rintro ⟨D, σ, q⟩ _ ⟨T', hσ, rfl⟩
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) r o := hσ
    exact ⟨rfl, fun he => absurd he one_dom_ne⟩
  · rintro ⟨D', σ, q⟩ ⟨D, x⟩ ⟨hsub, rfl⟩
    exact (ShLeB387.refl G _).fewer hsub

end RetLe

end SC.Pool

end SSA.Vb0560279.Proofs
