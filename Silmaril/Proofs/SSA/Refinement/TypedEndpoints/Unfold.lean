module

public import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Segment
public import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Node
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeUnfold.Thms

/-!
# One unfolding of typed equality

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. Adapts his
`TEqFRev.at_end` in the public `PoolBridgeUnfold` port. In particular
the strengthened exit relation with safety on both sides is his.
The stuck suffix argument using replay, replacement and splicing is new.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (hI0 : ∀ a w, M.step a w ≠ some ∅)

open Machine

include hW hM hE hI hsem hI0 in
theorem unfolding {R : TEqRel A S W F X}
    (hR : ∀ Q Sp D c d p, Monotone Sp → R Q Sp D c d p →
      Observations.Order M sem {Observations.dead} Sp D c d p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp s c d p) :
    Observations.Order M sem {Observations.dead} Sp s c d p := by
  have base := hF.le hW hM hE hI hsem (fun _ _ _ _ _ _ m h => (hR _ _ _ _ _ _ m h).base) hSpm
  refine OpenLock.Correspondence.order_iff.mpr ⟨base, ?_⟩
  intro E _ D q t T o hD hS hSp hfit q' stuck
  have good := good_one_of_safeDRev base.safe hD hSp hfit
  obtain ⟨D₁, σ₁, q₁, hr, ⟨c₁, p₁, e, ht₁, hce⟩, suffix⟩ :=
    through_end hI0 (t := t) rfl good stuck
  have hs := base.safe
  have hs' := base.safe'
  obtain ⟨z₀, hK, hK', ht, ht', hh, hF₀, hf, hN, hq⟩ := one_start hsem
    (hs.supports.mono (Finset.coe_subset.2 hD)) (hs'.supports.mono (Finset.coe_subset.2 hD)) hS hfit
  -- the token of `t` and what the table says of it are those of the start
  obtain ⟨⟨c₁₀, h₁, ht₁₀⟩, hSp₁⟩ := seg_keeps (k := p.2) hr ⟨c, p.1, ht⟩
    (show StopOk sem Sp ((Cfg.one T t c p o : Cfg A S W F X).tok.val t) by
      rw [show (Cfg.one T t c p o : Cfg A S W F X).tok.val t = o from tokOne_val_self t o]
      exact hSp)
  obtain ⟨rfl, rfl⟩ : c₁ = c₁₀ ∧ p₁ = (h₁, p.2) :=
    Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₁₀))
  have hF₀' : FitsAt sem ((Cfg.one T t d p o).hole t p.2) (E.part q) z₀ := by rw [hh]; exact hF₀
  have kn := hK.seg hsem ht hF₀
  have kn' : AKnown (S := S) (E.seg S sem) D (Tree.cut d) p.1
      ((Cfg.one T t c p o).hole t p.2, q, z₀) := by
    rw [← hh]
    exact hK'.seg hsem ht' hF₀'
  -- Carry safety at precisely the names of the related ends.
  obtain ⟨B, B', N, e', c₁', π, Dp, hsub, -, ⟨hER, hse, hse'⟩, hce', hK₁, hK₂, hπ, hreach⟩ :=
    end_rel (ρ := fun G e e' h' => EndRel sem R Q Sp G e e' (h', p.2) ∧
        (∀ tt : FsTree A (thrSigF A F S) X, e = Sum.inr tt →
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2)) ∧
        ∀ tt : FsTree A (thrSigF A F S) X, e' = Sum.inr tt →
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2))
      hW hE hI hsem hK ht hK' ht' hh hF₀ hf
      (fun B N e h₂ s₁ hx avoid => by
        obtain ⟨B', e', hx', hd, hER⟩ := hF.seg.left.exits _ D _ hD hN hq hf B N e h₂ s₁ hx avoid
        obtain ⟨D', hD', -, hsafe⟩ := SafeDRev.aexits (τ := p.2) hI hW hx rfl kn hD hs
        obtain ⟨D'', hD'', -, hsafe'⟩ := SafeDRev.aexits (τ := p.2) hI hW hx' rfl kn' hD hs'
        refine ⟨B', e', hx', hd, hER, fun tt et => (hsafe tt et).1.weaken (hD'.trans ?_)
          (fun _ _ _ => subset_rfl) (fun _ _ h => hSpm h), fun tt et =>
          (hsafe' tt et).1.weaken (hD''.trans ?_) (fun _ _ _ => subset_rfl) (fun _ _ h => hSpm h)⟩
        · intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto
        · intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto)
      hr ht₁ hce ∅
  have hDD₁ : D ⊆ D₁ := (Finset.subset_union_left.trans Finset.subset_union_left).trans hsub
  have hc₁s := (Cfg.supports_thr hK₁.pool ht₁).2.1
  have hc₁s' := (Cfg.supports_thr hK₂.pool
    (show (σ₁.setThr t c₁' (h₁, p.2)).pool.val t = some (c₁', (h₁, p.2)) from
      FMap.val_insert_self _ _ _)).2.1
  rcases hER with ⟨x, rfl, rfl⟩ | ⟨tt, tt', k, v, κ, κ', rfl, rfl, etc, etc', hNR⟩
  · -- an exit: the two pools are the same
    obtain rfl : c₁ = c₁' := Tree.cut_ret_inj hc₁s hc₁s' hce hce'
    rw [Cfg.setThr_self ht₁] at hreach
    exact splice hW hE hsem hK' hDD₁ hK₁ hπ hreach suffix
  · obtain rfl : c₁ = Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) κ :=
      (Tree.cut_eq_ret hc₁s hce).trans etc
    obtain rfl : c₁' = Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) κ' :=
      (Tree.cut_eq_ret hc₁s' hce').trans etc'
    have cmp := node hW hM hE hI hsem hSpm (etc ▸ hse tt rfl) (etc' ▸ hse' tt' rfl)
      (fun r m G u hg => hR _ _ _ _ _ _ (EndMode.stop_mono sem hSpm m) (hNR r m G u hg))
    have incl : D ∪ N ∪ (B ∪ B') ⊆ D₁ ∪ B' := by
      intro a ha
      have := @hsub a
      simp only [Finset.mem_union] at ha this ⊢
      tauto
    have known := hK₁.mono (Finset.subset_union_left (s₂ := B'))
    obtain ⟨_, reach, rfl⟩ := (segSys_le (M := M) (sem := sem) E t).reach rfl hr
    have good₁ := (GoodRev.reach reach good).mono (Finset.subset_union_left (s₂ := B'))
    -- Replay at the union of the two knowledge sets. The old suffix may
    -- itself allocate a name from B', so q' may first move to ρ • q'.
    obtain ⟨ρ, fixes, shifted⟩ := replay hW hE hsem hK.env hDD₁ hK₁ (π := 1)
      (fun _ _ => rfl) (L := D₁ ∪ B') (by simpa only [one_smul] using known) suffix
    simp only [one_smul] at shifted
    obtain ⟨ord, extra⟩ := OpenLock.Correspondence.order_iff.mp cmp
    have replaced := ord.replace_stuck hW hM hE hI hsem extra incl ht₁ known good₁ hSp₁ _ shifted
    have dst := known.setThr ht₁ (ord.safe'.supports.mono incl)
    have hit := splice hW hE hsem hK' (hDD₁.trans Finset.subset_union_left) dst hπ hreach replaced
    exact rename hE hsem hK' fixes hit

end SSA.Refinement.TypedEndpoints.Proofs
