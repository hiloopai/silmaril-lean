module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLoopCong.lean`.
The final shadow and step budget are independent of the fallback and spare rounds.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

theorem cut_reserve {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∀ σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A), PRel (Bnd (Tree.dagger c)) InlRel σ₀ u.2.1 →
      ∃ (σ₀' : Cfg 𝔸 S W Fml (Y ⊕ A)) (n : ℕ), PRel (Bnd (Tree.dagger c)) InlRel σ₀' u'.2.1 ∧
        ∀ (k : ℕ) (d : A → Tree (thrSigF 𝔸 Fml S).R Y) (τ : Cfg 𝔸 S W Fml Y),
          PRel (CutGE c d (n + k)) InlRel σ₀ τ → ∃ τ',
            (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧
              PRel (CutGE c d k) InlRel σ₀' τ' := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro σ₀ hP
    exact ⟨σ₀, 0, hP, fun k _ τ hτ => ⟨τ, Sys.Reach.refl _, by simpa using hτ⟩⟩
  | head htr _ ih =>
    intro σ₀ hP
    rcases htr with hs | ⟨acc, hm⟩
    · -- a step of a thread
      have hs' : EStep M sem E.part _ _ := hs
      cases hs' with
      | @mk D σ σ₁ q s B N z hF hst hd =>
        obtain ⟨⟨x, p⟩, hx⟩ := FMap.mem_dom_iff.1 hst.mem_pool
        have hxb : x ≠ ⊥ := hst.ne_bot hx
        obtain ⟨a, ha, hax⟩ := hP.thr' hx
        have hax' : x = Tree.bind a (Sum.elim Tree.ret (Tree.dagger c)) := hax
        -- the thread goes through the rounds that do nothing
        obtain ⟨j, a', ha'b, ha'r, he, hcut⟩ := Tree.dagger_norm (c := c) a (hax' ▸ hxb)
        have hxa' : x = Tree.bind a' (Sum.elim Tree.ret (Tree.dagger c)) := hax'.trans he.symm
        have hP' : PRel (Bnd (Tree.dagger c)) InlRel (σ₀.setThr s a' p) σ := by
          have := hP.setThr s (c := a') (c' := x) (show Bnd (Tree.dagger c) a' x from hxa') p
          rwa [Cfg.setThr_self hx] at this
        have hs₀ : (σ₀.setThr s a' p).pool.val s = some (a', p) := by simp [Cfg.setThr]
        obtain ⟨σ₀₁, hst₀, hR₀⟩ := hst.rel hP'.flip (fun c₁ a₁ p₁ hc₁ ha₁ _ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hc₁))
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs₀.symm.trans ha₁))
          rw [hxa']
          exact (head_bnd _ ha'b ha'r).flip)
        obtain ⟨σ₀', n, hlast, hn⟩ := ih σ₀₁ hR₀.flip
        refine ⟨σ₀', j + n, hlast, fun k d τ hτ => ?_⟩
        rw [Nat.add_assoc] at hτ
        let n₁ := n + k
        change PRel (CutGE c d (j + n₁)) InlRel σ₀ τ at hτ
        obtain ⟨y, hy, m, hm, rfl⟩ := hτ.thr ha
        have hjm : j ≤ m := (Nat.le_add_right j n₁).trans hm
        have hy' : Tree.bind a (Sum.elim Tree.ret (Tree.cutOff c d m)) =
            Tree.bind a' (Sum.elim Tree.ret (Tree.cutOff c d (m - j))) := by
          have := hcut d (m - j)
          rwa [Nat.add_sub_cancel' hjm] at this
        have hτ' : PRel (CutGE c d n₁) InlRel (σ₀.setThr s a' p) τ := by
          have := (hτ.mono (Rt' := CutGE c d n₁) (fun _ _ ⟨m', hm', e⟩ =>
            ⟨m', (Nat.le_add_left n₁ j).trans hm', e⟩) fun _ _ h => h).setThr s (c := a')
              (show CutGE c d n₁ a' _ from ⟨m - j, by omega, hy'⟩) p
          rwa [Cfg.setThr_self hy] at this
        obtain ⟨τ₁, hstτ, hR₁⟩ := hst₀.rel hτ' (fun a₁ y₁ p₁ ha₁ hy₁ _ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs₀.symm.trans ha₁))
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hy.symm.trans hy₁))
          rw [hy']
          exact head_cutGE ha'b ha'r (by omega))
        have hstep : (sys M sem E).step (D, τ, q) (D ∪ N ∪ supp z.1, τ₁, q) :=
          EStep.mk (part := E.part) (hτ.fitsAt (hP.fitsAt_iff.1 hF)) hstτ hd
        obtain ⟨τ', hreach, h2⟩ := hn k d τ₁ hR₁
        exact ⟨τ', (Sys.Reach.step hstep).trans hreach, h2⟩
    · -- a move of the environment
      have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') _ _ := hm
      cases hm' with
      | @mk D σ σ₁ q q₁ B N l z hF hmE hmv hfit hd =>
        obtain ⟨l₀, σ₀₁, hm₀, hR₀, hl₀⟩ := hmv.rel hP.flip
        obtain ⟨σ₀', n, hlast, hn⟩ := ih σ₀₁ hR₀.flip
        refine ⟨σ₀', n, hlast, fun k d τ hτ => ?_⟩
        obtain ⟨l', τ₁, hmτ, hR₁, hl'⟩ := hm₀.rel hτ
        obtain rfl := lrel_inl hl₀ hl'
        have hmove : (sys M sem E).move (D, τ, q) acc (D ∪ N ∪ supp z.1, τ₁, q₁) :=
          EMove.mk (part := E.part) (hτ.fitsAt (hP.fitsAt_iff.1 hF)) hmE hmτ
            (hR₁.fits_iff.2 (hR₀.fits_iff.2 hfit)) hd
        obtain ⟨τ', hreach, h2⟩ := hn k d τ₁ hR₁
        exact ⟨τ', (Sys.Reach.move hmove).trans hreach, h2⟩

end SSA.Refinement.Context.Proofs
