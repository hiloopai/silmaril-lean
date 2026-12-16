module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeUnfold.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeUnfold.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : TEqRel 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml}
  {o : Option Fml}

open Pool in
theorem TEqFRev.proof_at_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeSRev M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) :
    RunLe M sem E D u₁ (D, Cfg.one T t c' p o, q) := by
  obtain ⟨D₁, σ₁, q₁⟩ := u₁
  obtain ⟨c₁, p₁, e, ht₁, hce⟩ := he
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c p :=
    hF.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c' p :=
    hF.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  obtain ⟨z₀, hK, hK', ht, ht', hh, hF₀, hf, hN, hq⟩ := one_start hsem
    (hs.supports.mono (Finset.coe_subset.2 hD)) (hs'.supports.mono (Finset.coe_subset.2 hD)) hS hfit
  -- the token of `t` and what the table says of it are those of the start
  obtain ⟨⟨c₁₀, h₁, ht₁₀⟩, hSp₁⟩ := seg_keeps (k := p.2) hr ⟨c, p.1, ht⟩
    (show StopOk sem Sp ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t) by
      rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t = o from tokOne_val_self t o]
      exact hSp)
  obtain ⟨rfl, rfl⟩ : c₁ = c₁₀ ∧ p₁ = (h₁, p.2) :=
    Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₁₀))
  have hF₀' : FitsAt sem ((Cfg.one T t c' p o).hole t p.2) (E.part q) z₀ := by rw [hh]; exact hF₀
  have kn := hK.seg hsem ht hF₀
  have kn' : AKnown (S := S) (E.seg S sem) D (Tree.cut c') p.1
      ((Cfg.one T t c p o).hole t p.2, q, z₀) := by
    rw [← hh]
    exact hK'.seg hsem ht' hF₀'
  -- the pool of `c'` comes to a related end, and both ends are safe
  obtain ⟨B, B', N, e', c₁', π, Dp, hsub, -, ⟨hER, hse, hse'⟩, hce', hK₁, hK₂, hπ, hreach⟩ :=
    end_rel (ρ := fun G e e' h' => EndRel sem R Q Sp G e e' (h', p.2) ∧
        (∀ tt : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr tt →
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2)) ∧
        ∀ tt : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e' = Sum.inr tt →
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2))
      hW hE hI hsem hK ht hK' ht' hh hF₀ hf
      (fun B N e h₂ s₁ hx F => by
        obtain ⟨B', e', hx', hd, hER⟩ := hF.seg.left.exits _ D _ hD hN hq hf B N e h₂ s₁ hx F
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
  have hfin : RunLe M sem E D (Dp, π • σ₁.setThr t c₁' (h₁, p.2), π • q₁)
      (D, Cfg.one T t c' p o, q) := RunLe.of_reach hreach
  have hc₁s := (Cfg.supports_thr hK₁.pool ht₁).2.1
  have hc₁s' := (Cfg.supports_thr hK₂.pool
    (show (σ₁.setThr t c₁' (h₁, p.2)).pool.val t = some (c₁', (h₁, p.2)) from
      FMap.val_insert_self _ _ _)).2.1
  rcases hER with ⟨x, rfl, rfl⟩ | ⟨tt, tt', k, v, κ, κ', rfl, rfl, etc, etc', hNR⟩
  · -- an exit: the two pools are the same
    obtain rfl : c₁ = c₁' := Tree.cut_ret_inj hc₁s hc₁s' hce hce'
    have eσ : σ₁.setThr t c₁ (h₁, p.2) = σ₁ :=
      Cfg.eq_of_hole (k := p.2) (k' := p.2) (Cfg.hole_setThr σ₁ t p.2 c₁ (h₁, p.2))
        (FMap.val_insert_self _ _ _) ht₁
    rw [eσ] at hfin
    exact (RunLe.catch (u := (D₁, σ₁, q₁)) hW hE hsem hK.env hDD₁ hK₁ hπ).trans hfin
  · -- a thread node: (P4) at the node, and (P3) at the pool of the end
    obtain rfl : c₁ = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
      (Tree.cut_eq_ret hc₁s hce).trans etc
    obtain rfl : c₁' = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' :=
      (Tree.cut_eq_ret hc₁s' hce').trans etc'
    have hle : LeSRev M sem Sp (D ∪ N ∪ (B ∪ B'))
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2) :=
      LeSRev.thr hW hM hE hI hsem (fun _ _ h => hSpm h) (etc ▸ hse tt rfl) (etc' ▸ hse' tt' rfl)
        (fun r m G' p' hg => hR _ _ _ _ _ _ (EndMode.stop_mono sem hSpm m) (hNR r m G' p' hg))
    have hG₂ : D ∪ N ∪ (B ∪ B') ⊆ D₁ ∪ B' := by
      intro a ha
      have := @hsub a
      simp only [Finset.mem_union] at ha this ⊢
      tauto
    have hgood : Pool.GoodRev M sem D₁ σ₁ (E.part q₁) := by
      obtain ⟨_, hr', rfl⟩ := (segSys_le (M := M) (sem := sem) E t).reach rfl hr
      exact GoodRev.reach hr' (good_one_of_safeDRev hs hD hSp hfit)
    have hP := hle.poolLe hW hM hE hI hsem hG₂ ht₁ (hK₁.mono Finset.subset_union_left)
      (hgood.mono Finset.subset_union_left) hSp₁
    have h1 : RunLe M sem E D (D₁, σ₁, q₁) (D₁ ∪ B', σ₁, q₁) := by
      have := RunLe.catch (M := M) (sem := sem) (u := (D₁, σ₁, q₁)) hW hE hsem hK.env
        (Dp := D₁ ∪ B') (π := 1) hDD₁ hK₁ (fun _ _ => rfl)
      simpa only [one_smul] using this
    have hK₂' : Pool.Known E (D₁ ∪ B')
        (σ₁.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2)) q₁ :=
      hK₂.mono (by
        intro a ha
        have := @hsub a
        simp only [Finset.mem_union] at ha this ⊢
        tauto)
    have h3 := RunLe.catch (M := M) (sem := sem)
      (u := (D₁ ∪ B', σ₁.setThr t (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') (h₁, p.2),
        q₁)) hW hE hsem hK.env (Dp := Dp) (hDD₁.trans Finset.subset_union_left) hK₂' hπ
    exact ((h1.trans hP.runLe).trans h3).trans hfin

open Pool in
theorem TEqFRev.proof_le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeSRev M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqFRev sem R Q Sp D₀ c c' p) : LeSRev M sem Sp D₀ c c' p := by
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c p :=
    hF.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c' p :=
    hF.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have key : ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
      (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D₀ ⊆ D → Start E D T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      (∀ σ₂ q₂, Ends M sem E D (Cfg.one T t c p o) q σ₂ q₂ →
        Ends M sem E D (Cfg.one T t c' p o) q σ₂ q₂) ∧
      (∀ q₂, Covers M sem E D (Cfg.one T t c p o) q q₂ →
        Covers M sem E D (Cfg.one T t c' p o) q q₂) ∧
      (∀ q₂, DivAt M sem E D (Cfg.one T t c p o) q q₂ →
        DivAt M sem E D (Cfg.one T t c' p o) q q₂) ∧
      (Infs M sem E D (Cfg.one T t c p o) q → Infs M sem E D (Cfg.one T t c' p o) q) := by
    intro E _ D q t T o hD hS hSp hfit
    obtain ⟨hin₁, hin₂, hin₃⟩ := hF.pool_in_seg hW hE hI hsem hD hS hfit
    have hK' : Pool.Known E D (Cfg.one T t c' p o) q :=
      hS.known (hs'.supports.mono (Finset.coe_subset.2 hD))
    have hcatch := fun {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
        (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) =>
      hF.proof_at_end hW hM hE hI hsem hR hSpm hD hS hSp hfit hr he
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro σ₂ q₂ ⟨hemp, D₂, hr⟩
      rcases reach_seg (t := t) hr rfl with ⟨-, hone⟩ | ⟨u₁, hseg, he, hr'⟩
      · exact (Finset.singleton_ne_empty t (hone.symm.trans hemp)).elim
      · exact (hcatch hseg he).ends hE hsem hK' hr' hemp
    · rintro q₂ ⟨D₂, σ₂, hr⟩
      rcases reach_seg (t := t) hr rfl with ⟨hseg, -⟩ | ⟨u₁, hseg, he, hr'⟩
      · exact hin₁ _ _ _ hseg
      · exact (hcatch hseg he).covers hE hsem hK' hr'
    · rintro q₂ ⟨D₂, σ₂, hr, hd⟩
      rcases reach_seg (t := t) hr rfl with ⟨hseg, hone⟩ | ⟨u₁, hseg, he, hr'⟩
      · rcases div_seg (t := t) hd hone with hd' | ⟨⟨D₁, σ₁, q₁⟩, hseg', hq, he, hd'⟩
        · exact hin₂ _ _ _ hseg hd'
        · obtain rfl : q₁ = q₂ := hq
          exact (hcatch (hseg.trans hseg') he).divAt hE hsem hK' (Sys.Reach.refl _) hd'
      · exact (hcatch hseg he).divAt hE hsem hK' hr' hd
    · intro hi
      rcases inf_seg (t := t) hi rfl with hi' | ⟨u₁, hseg, he, hi'⟩
      · exact hin₃ hi'
      · exact (hcatch hseg he).inf hi'
  exact ⟨hs, hs', fun E _ D q t T o hD hS hSp hfit σ₂ q₂ => (key E D q t T o hD hS hSp hfit).1 σ₂ q₂,
    fun E _ D q t T o hD hS hSp hfit q₂ => (key E D q t T o hD hS hSp hfit).2.1 q₂,
    fun E _ D q t T o hD hS hSp hfit q₂ => (key E D q t T o hD hS hSp hfit).2.2.1 q₂,
    fun E _ D q t T o hD hS hSp hfit => (key E D q t T o hD hS hSp hfit).2.2.2⟩

end Machine

end SSA
