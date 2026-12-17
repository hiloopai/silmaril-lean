module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSeg.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_validRuns_of_safeD (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p :=
  Machine.SafeDRev.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) hs

theorem RoR.proof_of_roSeg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hro : M.RoSeg D c p.1) : RoR M sem D c p := by
  have hc := hs.supports
  have hv := proof_validRuns_of_safeD hs
  rcases hro.cases hE hW hP hc hp with h0 | ⟨x, hx⟩
  · refine Or.inr (EquivR.of_cut hW hE hI hsem hnb hv (ValidRuns.bot _ _ D p) ?_).1
    rw [Tree.cut_bot]
    exact h0
  · have hxs : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
      fun π hπ => by
        rw [Tree.smul_ret, Machine.supports_of_agree_inl hI hW hc hp hx π hπ]
    refine Or.inl ⟨x, (EquivR.of_cut hW hE hI hsem hnb hv
      (proof_validRuns_of_safeD (Machine.safeD_retRev hxs trivial)) ?_).1⟩
    rw [Tree.cut_ret]
    exact hx

theorem RoR.proof_of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hπ : M.PiSafeRev sem M.psiRo (thrGen .ro) Q (fun _ => ∅) D c p) : RoR M sem D c p :=
  RoR.proof_of_roSeg hW hE hI hP hsem hnb hp hs
    ⟨hπ.unfold.seg, fun D' e h' hx => by
      obtain ⟨x, rfl, -⟩ := hπ.ends_exits (fun _ _ _ hg => thrGen_ro hg) D' e h' hx
      exact ⟨x, rfl⟩⟩

theorem DetR.proof_of_ends (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) : DetR M sem D c p := by
  have hc := hs.supports
  have hcc := Tree.supports_cut (𝔸 := 𝔸) hc
  have hun : FunSupports (↑D : Set 𝔸) (Tree.unEnd : Tree.End 𝔸 Fml S X → Tree S.R X) :=
    Tree.funSupports_unEnd _
  have hc₀ : Supports (↑D : Set 𝔸) (Tree.exits c) := Tree.supports_exits hc
  refine ⟨∅, Tree.exits c, by rwa [Finset.union_empty], ?_, ?_⟩
  · -- `Ψ_det` of the first segment with its exits as results
    refine Machine.psiDet_bind hE hI hW hP hcc hun hΨ fun D' z h' hx => ?_
    obtain ⟨x, rfl, -⟩ := he D' z h' hx
    exact Machine.psiDet_ret D' x h'
  · rw [Finset.union_empty]
    refine (EquivR.of_cut hW hE hI hsem hnb (proof_validRuns_of_safeD hs)
      (proof_validRuns_of_safeD (safeD_thrF_exits hs he)) ?_).1
    -- the two first segments agree along frames
    rw [Tree.cut_thrF, Tree.exits, Tree.bind_assoc]
    have h1 : M.AgreeNom D (Tree.bind (Tree.cut c) Tree.ret)
        (Tree.bind (Tree.cut c) fun e =>
          Tree.bind (Tree.unEnd e) fun x => Tree.ret (Sum.inl x)) p.1 := by
      refine Machine.AgreeNom.bind hE hI hW hcc hcc hp (fun π _ e => Tree.smul_ret π e)
        (fun π hπ e => ?_) (Machine.AgreeNom.refl _ _ _) fun e h' hx => ?_
      · rw [Tree.smul_bind, hun π hπ]
        congr 1
        funext x
        rw [Tree.smul_ret, Sum.smul_inl, smul_inv_smul]
      · obtain ⟨E, _, D₁, q, B, N, q', hD₁, hN, hq, hfit, hex⟩ := hx
        obtain ⟨D', h₁, hend, -, -⟩ := Machine.AExits.segEnd hI hW hP hex
          ⟨hN, hcc.mono (Finset.coe_subset.2 hD₁), hp.trans hD₁, hq⟩ hD₁ hcc
          (Machine.psiDet_safe hΨ) (join_emp p.1)
        obtain ⟨x, rfl, -⟩ := he D' e h₁ hend
        simp only [Tree.unEnd, Sum.elim_inl, Tree.ret_bind]
        exact Machine.AgreeNom.refl _ _ _
    rwa [Tree.bind_ret] at h1

theorem NbR.proof_of_piSafe
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hSpm : ∀ D₁ D₂ : Finset 𝔸, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hπ : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p) : NbR M sem Sp D c p := by
  have hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p :=
    Machine.SafeDRev.validRuns (fun _ _ _ => Set.Subset.rfl) hSpm hs
  refine nbR_iff.2 fun E _ D₁ q t T o hD hSt hSp hfit q' => ?_
  rintro ⟨D', σ', hr, hne, hdead⟩
  have hG₀ : GoodRev M sem D₁ (Cfg.one T t c p o) (E.part q) := good_one_of_safeDRev hs hD hSp hfit
  have hSp' : StopOk sem Sp ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t) := by
    rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t = o from tokOne_val_self t o]
    exact hSp
  have hone : ∀ t' c' p', (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t' = some (c', p') →
      t' = t ∧ c' = c ∧ p' = p := by
    intro t' c' p' h
    by_cases e : t' = t
    · subst e
      rw [show (Cfg.one T t' c p o : Cfg 𝔸 S W Fml X).pool.val t' = some (c, p) from
        FMap.val_single_self _ _] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl, rfl⟩
    · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t' = none from
        FMap.val_single_of_ne e _] at h
      cases h
  have hI₀ : NbInv M sem E (D₁, Cfg.one T t c p o, q) (D₁, Cfg.one T t c p o, q) := by
    refine NbInv.start hG₀ ?_ (fun t' c' p' h => ?_) (fun t' c' p' h _ => ?_)
    · show (FMap.single t (c, p)).dom ⊆ D₁
      rw [FMap.dom_single]
      exact Finset.singleton_subset_iff.2 hSt.id
    · obtain ⟨rfl, rfl, rfl⟩ := hone t' c' p' h
      exact NbFresh.mid ⟨D, hD, hπ.conseq (fun _ => Set.subset_univ _) (StopOk.stopPost hSp')⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hone t' c' p' h
      exact psiNb_mono hπ.unfold.seg hD
  have hI' := hI₀.reach hr
  have hok := hv.runs E D₁ q t T o hD hSt hSp hfit D' σ' q' hr
  obtain ⟨z, hz⟩ := hI'.good.fits
  obtain ⟨t', ht'⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨⟨c', p'⟩, hc'⟩ := FMap.mem_dom_iff.1 ht'
  by_cases hend : σ'.AtEnd t'
  · obtain ⟨s', hs'⟩ := nb_progress (E := E) (q := q') hI'.good hI'.mid hend
    exact hdead.2 s' (Or.inl hs')
  · rcases Tree.thr_cases c' with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · exact hdead.1 ⟨t', p', hc'⟩
    · exact hend ⟨_, p', _, hc', Tree.cut_ret x⟩
    · exact not_dead_act hz hok.nofault hc'
        (fun O hO => Set.nonempty_iff_ne_empty.2 fun h0 => hnb ⟨k, v⟩ z.1 (h0 ▸ hO)) hdead
    · exact hend ⟨_, p', _, hc', Tree.cut_thr k v κ⟩

end Pool

end SSA
