module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrame.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrame.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDFRev.proof_gives_node {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {Y : Type u}
    [Nominal 𝔸 Y] {κ₀ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R Y}
    (Q₀ : Finset 𝔸 → Set (Y × Part 𝔸 W Fml))
    (hF : M.SafeDFRev sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hsup : Supports (↑G : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ₀)) :
    M.SafeDFRev sem (GivesRel sem G p k v κ₀ Q₀) Q₀ (fun _ => Set.univ) G
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ₀) p := by
  cases k with
  | fork =>
    obtain ⟨P, Qf⟩ := v
    obtain ⟨hP, pc, pp, hpc, hj, -⟩ := hF.fork P Qf κ rfl
    exact safeDF_forkRev hsup hP hpc hj fun a ha =>
      ⟨⟨Sum.inr PUnit.unit, .child Qf, ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩,
          rfl, rfl⟩,
        fun pp' hj' => ⟨Sum.inl a, .main, ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inr ⟨rfl, rfl, hj'⟩⟩,
          rfl, rfl⟩⟩
  | stop => exact safeDF_stopRev hsup (Set.mem_univ _)
  | join =>
    obtain ⟨Qf, p₀, hj, -⟩ := hF.join v κ rfl
    exact safeDF_joinRev hsup hj fun pq hpq p' hj' =>
      ⟨PUnit.unit, .main, ⟨Qf, p₀, pq, hj, hpq, hj', rfl, rfl⟩, rfl, rfl⟩
  | detach =>
    obtain ⟨Qf, p₀, hj, he, -⟩ := hF.detach v κ rfl
    exact safeDF_detachRev hsup hj he ⟨PUnit.unit, .main, ⟨Qf, hj, he, rfl, rfl⟩, rfl, rfl⟩
  | newlock =>
    obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hF.newlock v κ rfl
    exact safeDF_newlockRev hsup hP hpR hj fun ℓ hℓ p' hj' =>
      ⟨ℓ, .main, ⟨pR, p₀, hpR, hj, hℓ, hj', rfl, rfl⟩, rfl, rfl⟩
  | acquire =>
    obtain ⟨cl, p₀, hcl, hj, -⟩ := hF.acquire v κ rfl
    exact safeDF_acquireRev hsup hcl hj fun pR hpR p₁ p' hj₁ hj₂ =>
      ⟨PUnit.unit, .main, ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hj₁, hj₂, rfl, rfl⟩, rfl, rfl⟩
  | release =>
    obtain ⟨cl, p₀, pR, p₁, hcl, hpr, hj, hpR, hjR, -⟩ := hF.release v κ rfl
    exact safeDF_releaseRev hsup hcl hpr hj hpR hjR fun p' hj' =>
      ⟨PUnit.unit, .main, ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hjR, hj', rfl, rfl⟩, rfl, rfl⟩
  | destroy =>
    obtain ⟨Rf, p₀, hj, -⟩ := hF.destroy v κ rfl
    exact safeDF_destroyRev hsup hj fun pR hpR p' hj' =>
      ⟨PUnit.unit, .main, ⟨Rf, p₀, pR, hj, hpR, hj', rfl, rfl⟩, rfl, rfl⟩

theorem Gives.proof_unframeRev (hW1 : NomSepAlg.W1 𝔸 W) {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {f pf : Part 𝔸 W Fml}
    (hF : M.SafeDFRev sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hj : Join p f pf) (hpf : supp pf ⊆ G) {r : ThrKind.Ret 𝔸 k}
    {m : EndMode Fml} {G' : Finset 𝔸} {p'' : Part 𝔸 W Fml} (hg : Gives sem G pf k v r m G' p'') :
    ∃ p', Gives sem G p k v r m G' p' ∧
      ((m = .main ∧ Join p' f p'') ∨ ((∃ Qf, m = .child Qf) ∧ p'' = p')) ∧
      supp p'' ⊆ G' := by
  -- the node with the continuations `ret`, which say at which result they are
  have hsup₀ : Supports (↑G : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩
      (fun r => (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R (ThrKind.Ret 𝔸 k)))) :=
    fun π hπ => by
      refine (Tree.smul_node_fixed π (Tree.supports_node_act hF.sup π hπ) _).trans ?_
      congr 1
      funext r
      exact (Tree.smul_ret π _).trans (congrArg Tree.ret (smul_inv_smul π r))
  have h1 := hF.proof_gives_node (fun _ => Set.univ) hsup₀
  have h2 := h1.frame (R' := fun _ _ G' c' pf' => ∃ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml)
      (p' : Part 𝔸 W Fml), Gives sem G p k v r m G' p' ∧ c' = Tree.ret r ∧
        ((m = .main ∧ Join p' f pf') ∨ ((∃ Qf, m = .child Qf) ∧ pf' = p'))) hj
    (fun D' c' p' pf' hj' ⟨r, m, hg, hc, hQ⟩ => ⟨r, m, p', hg, hc, Or.inl ⟨by
      cases m with
      | main => rfl
      | child Qf =>
        have h3 := congrFun hQ ∅
        have h4 : ((r, emp) : ThrKind.Ret 𝔸 k × Part 𝔸 W Fml) ∈
            (Set.univ : Set (ThrKind.Ret 𝔸 k × Part 𝔸 W Fml)) := Set.mem_univ _
        rw [h3] at h4
        exact (Set.notMem_empty _ h4).elim, hj'⟩⟩)
    (fun Qf D' c' p' ⟨r, m, hg, hc, hQ⟩ => ⟨r, m, p', hg, hc, Or.inr ⟨by
      cases m with
      | main =>
        have h3 : (∅ : Set (ThrKind.Ret 𝔸 k × Part 𝔸 W Fml)) = Set.univ := congrFun hQ ∅
        have h4 : ((r, emp) : ThrKind.Ret 𝔸 k × Part 𝔸 W Fml) ∈
            (Set.univ : Set (ThrKind.Ret 𝔸 k × Part 𝔸 W Fml)) := Set.mem_univ _
        rw [← h3] at h4
        exact (Set.notMem_empty _ h4).elim
      | child Qf' => exact ⟨Qf', rfl⟩, rfl⟩⟩)
  obtain ⟨⟨r₀, m₀, p', hg₀, hc, hdisj⟩, hsup⟩ := h2.gives hW1 hpf hg
  obtain rfl : r = r₀ := Tree.ret_inj hc
  obtain rfl : m₀ = m := hg₀.mode_unique hg
  exact ⟨p', hg₀, hdisj, hsup⟩

theorem TEqRev.proof_frame (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {f pf : Part 𝔸 W Fml}
    (h : M.TEqRev sem Q Sp D c c' p) (hj : Join p f pf) (hfD : supp f ⊆ D) :
    M.TEqRev sem (framePostD Q f) (frameStopD Sp f) D c c' pf := by
  refine TEqRev.coind (fun Q' Sp' D c c' k => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (h : Part 𝔸 W Fml), Q' = framePostD Q f ∧
      Sp' = frameStopD Sp f ∧ Join h f k ∧ supp f ⊆ D ∧
      M.TEqRev sem Q Sp D c c' h) ?_ ⟨Q, Sp, p, rfl, rfl, hj, hfD, h⟩
  clear h hj hfD
  rintro Q' Sp' D c c' k ⟨Q, Sp, h, rfl, rfl, hj, hfD, ht⟩
  have hF := ht.unfold
  have hWp : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW
  have hk : supp k ⊆ D := by
    rw [hWp _ _ _ hj]
    exact Finset.union_subset hF.part hfD
  refine ⟨hk, hF.safe.frame hj, hF.safe'.frame hj, ?_⟩
  have hseg := RelNom.cut_frameRev hI hW (τ := h.2) hj.1 (supp_fst_sub hfD) (supp_fst_sub hF.part)
    hF.safe hF.safe' hF.seg
  refine hseg.mono subset_rfl ?_
  rintro G e e' hf' ⟨h', hj', he, hDG, hh', D'', hD'', hsafe⟩
  have hjp : Join ((h', h.2) : Part 𝔸 W Fml) f (hf', k.2) := ⟨hj', hj.2⟩
  rcases he with ⟨x, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, et, et', hn⟩
  · exact Or.inl ⟨x, rfl, rfl⟩
  · refine Or.inr ⟨t, t', k₀, v, κ, κ', rfl, rfl, et, et', fun r m G' p'' hg => ?_⟩
    obtain ⟨κs, hnode⟩ : ∃ κs : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R X,
        M.SafeDRev sem Q Sp D'' (Tree.node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) κs) (h', h.2) := by
      rcases hsafe with hs | hs
      · exact ⟨κ, et ▸ (hs t rfl).1⟩
      · exact ⟨κ', et' ▸ (hs t' rfl).1⟩
    have hn0 := hnode.weaken (Q' := fun _ => Set.univ) (Sp' := fun _ => Set.univ) hD''
      (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _)
    have hsp : supp ((hf', k.2) : Part 𝔸 W Fml) ⊆ G := by
      rw [hWp _ _ _ hjp, supp_prod]
      exact Finset.union_subset
        (Finset.union_subset hh' (((supp_snd_sub hF.part).trans hDG))) (hfD.trans hDG)
    obtain ⟨p', hg₀, hdisj, -⟩ := Gives.proof_unframeRev hW hn0.unfold hjp hsp hg
    rcases hdisj with ⟨rfl, hj''⟩ | ⟨⟨Qf, rfl⟩, rfl⟩
    · exact Or.inl ⟨Q, Sp, p', rfl, rfl, hj'', hfD.trans (hDG.trans hg.subset),
        hn r .main G' p' hg₀⟩
    · exact Or.inr (hn r (.child Qf) G' p'' hg₀)

end Machine

end SSA
