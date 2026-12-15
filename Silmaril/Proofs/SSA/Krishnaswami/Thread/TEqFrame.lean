module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrame.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Mode

variable {sem : Fml → Set (Part 𝔸 W Fml)} {G₁ G₁' G₂ G₂' : Finset 𝔸} {p₁ p₁' p₂ p₂' : Part 𝔸 W Fml}
  {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {r : ThrKind.Ret 𝔸 k} {m₁ m₂ : EndMode Fml}

theorem Gives.proof_mode_unique (h₁ : Gives sem G₁ p₁ k v r m₁ G₁' p₁')
    (h₂ : Gives sem G₂ p₂ k v r m₂ G₂' p₂') : m₁ = m₂ := by
  cases k with
  | fork =>
    obtain ⟨_, _, -, -, a, -, -, h⟩ := h₁
    obtain ⟨_, _, -, -, a', -, -, h'⟩ := h₂
    rcases h with ⟨hr, rfl, -⟩ | ⟨hr, rfl, -⟩ <;> rcases h' with ⟨hr', rfl, -⟩ | ⟨hr', rfl, -⟩
    · rfl
    · cases hr.symm.trans hr'
    · cases hr.symm.trans hr'
    · rfl
  | stop => exact h₁.elim
  | join =>
    obtain ⟨_, _, _, -, -, -, rfl, -⟩ := h₁
    obtain ⟨_, _, _, -, -, -, rfl, -⟩ := h₂
    rfl
  | detach =>
    obtain ⟨_, -, -, rfl, -⟩ := h₁
    obtain ⟨_, -, -, rfl, -⟩ := h₂
    rfl
  | newlock =>
    obtain ⟨_, _, -, -, -, -, rfl, -⟩ := h₁
    obtain ⟨_, _, -, -, -, -, rfl, -⟩ := h₂
    rfl
  | acquire =>
    obtain ⟨_, _, _, _, -, -, -, -, -, rfl, -⟩ := h₁
    obtain ⟨_, _, _, _, -, -, -, -, -, rfl, -⟩ := h₂
    rfl
  | release =>
    obtain ⟨_, _, _, _, -, -, -, -, -, rfl, -⟩ := h₁
    obtain ⟨_, _, _, _, -, -, -, -, -, rfl, -⟩ := h₂
    rfl
  | destroy =>
    obtain ⟨_, _, _, -, -, -, rfl, -⟩ := h₁
    obtain ⟨_, _, _, -, -, -, rfl, -⟩ := h₂
    rfl

end Mode

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDF.proof_gives_node {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {Y : Type u}
    [Nominal 𝔸 Y] {κ₀ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R Y}
    (Q₀ : Finset 𝔸 → Set (Y × Part 𝔸 W Fml))
    (hF : M.SafeDF sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hsup : Supports (↑G : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ₀)) :
    M.SafeDF sem (GivesRel sem G p k v κ₀ Q₀) Q₀ (fun _ => Set.univ) G
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ₀) p := by
  cases k with
  | fork =>
    obtain ⟨P, Qf⟩ := v
    obtain ⟨hP, pc, pp, hpc, hj, -⟩ := hF.fork P Qf κ rfl
    exact safeDF_fork hsup hP hpc hj fun a ha =>
      ⟨⟨Sum.inr PUnit.unit, .child Qf, ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩,
          rfl, rfl⟩,
        fun pp' hj' => ⟨Sum.inl a, .main, ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inr ⟨rfl, rfl, hj'⟩⟩,
          rfl, rfl⟩⟩
  | stop => exact safeDF_stop hsup (Set.mem_univ _)
  | join =>
    obtain ⟨Qf, p₀, hj, -⟩ := hF.join v κ rfl
    exact safeDF_join hsup hj fun pq hpq p' hj' =>
      ⟨PUnit.unit, .main, ⟨Qf, p₀, pq, hj, hpq, hj', rfl, rfl⟩, rfl, rfl⟩
  | detach =>
    obtain ⟨Qf, p₀, hj, he, -⟩ := hF.detach v κ rfl
    exact safeDF_detach hsup hj he ⟨PUnit.unit, .main, ⟨Qf, hj, he, rfl, rfl⟩, rfl, rfl⟩
  | newlock =>
    obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hF.newlock v κ rfl
    exact safeDF_newlock hsup hP hpR hj fun ℓ hℓ p' hj' =>
      ⟨ℓ, .main, ⟨pR, p₀, hpR, hj, hℓ, hj', rfl, rfl⟩, rfl, rfl⟩
  | acquire =>
    obtain ⟨cl, p₀, hcl, hj, -⟩ := hF.acquire v κ rfl
    exact safeDF_acquire hsup hcl hj fun pR hpR p₁ p' hj₁ hj₂ =>
      ⟨PUnit.unit, .main, ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hj₁, hj₂, rfl, rfl⟩, rfl, rfl⟩
  | release =>
    obtain ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hjR, -⟩ := hF.release v κ rfl
    exact safeDF_release hsup hcl hj hpR hjR fun p' hj' =>
      ⟨PUnit.unit, .main, ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hjR, hj', rfl, rfl⟩, rfl, rfl⟩
  | destroy =>
    obtain ⟨Rf, p₀, hj, -⟩ := hF.destroy v κ rfl
    exact safeDF_destroy hsup hj fun pR hpR p' hj' =>
      ⟨PUnit.unit, .main, ⟨Rf, p₀, pR, hj, hpR, hj', rfl, rfl⟩, rfl, rfl⟩

theorem Gives.proof_unframe (hW1 : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {f pf : Part 𝔸 W Fml}
    (hF : M.SafeDF sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hj : Join p f pf) (hpf : supp pf ⊆ G) (hL : LocksPrecise sem pf) {r : ThrKind.Ret 𝔸 k}
    {m : EndMode Fml} {G' : Finset 𝔸} {p'' : Part 𝔸 W Fml} (hg : Gives sem G pf k v r m G' p'') :
    ∃ p', Gives sem G p k v r m G' p' ∧
      ((m = .main ∧ Join p' f p'') ∨ ((∃ Qf, m = .child Qf) ∧ p'' = p')) ∧
      supp p'' ⊆ G' ∧ LocksPrecise sem p'' := by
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
  obtain ⟨⟨r₀, m₀, p', hg₀, hc, hdisj⟩, hsup, hL'⟩ := h2.gives hW1 hsemL hpf hL hg
  obtain rfl : r = r₀ := Tree.ret_inj hc
  obtain rfl : m₀ = m := hg₀.proof_mode_unique hg
  exact ⟨p', hg₀, hdisj, hsup, hL'⟩

theorem TEq.proof_frame (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {f pf : Part 𝔸 W Fml}
    (h : M.TEq sem Q Sp D c c' p) (hj : Join p f pf) (hfD : supp f ⊆ D)
    (hL : LocksPrecise sem pf) :
    M.TEq sem (framePostD Q f) (frameStopD Sp f) D c c' pf := by
  refine TEq.coind (fun Q' Sp' D c c' k => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (h : Part 𝔸 W Fml), Q' = framePostD Q f ∧
      Sp' = frameStopD Sp f ∧ Join h f k ∧ supp f ⊆ D ∧ LocksPrecise sem k ∧
      M.TEq sem Q Sp D c c' h) ?_ ⟨Q, Sp, p, rfl, rfl, hj, hfD, hL, h⟩
  clear h hj hfD hL
  rintro Q' Sp' D c c' k ⟨Q, Sp, h, rfl, rfl, hj, hfD, hL, ht⟩
  have hF := ht.unfold
  have hWp : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW
  have hk : supp k ⊆ D := by
    rw [hWp _ _ _ hj]
    exact Finset.union_subset hF.part hfD
  refine ⟨hk, hF.safe.frame hj, hF.safe'.frame hj, ?_⟩
  have hseg := RelNom.cut_frame hI hW (τ := h.2) hj.1 (supp_fst_sub hfD) (supp_fst_sub hF.part)
    hF.safe hF.safe' hF.seg
  refine hseg.mono subset_rfl ?_
  rintro G e e' hf' ⟨h', hj', he, hDG, hh', D'', hD'', hsafe⟩
  have hjp : Join ((h', h.2) : Part 𝔸 W Fml) f (hf', k.2) := ⟨hj', hj.2⟩
  rcases he with ⟨x, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, et, et', hn⟩
  · exact Or.inl ⟨x, rfl, rfl⟩
  · refine Or.inr ⟨t, t', k₀, v, κ, κ', rfl, rfl, et, et', fun r m G' p'' hg => ?_⟩
    obtain ⟨κs, hnode⟩ : ∃ κs : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R X,
        M.SafeD sem Q Sp D'' (Tree.node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) κs) (h', h.2) := by
      rcases hsafe with hs | hs
      · exact ⟨κ, et ▸ (hs t rfl).1⟩
      · exact ⟨κ', et' ▸ (hs t' rfl).1⟩
    have hn0 := hnode.weaken (Q' := fun _ => Set.univ) (Sp' := fun _ => Set.univ) hD''
      (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _)
    have hsp : supp ((hf', k.2) : Part 𝔸 W Fml) ⊆ G := by
      rw [hWp _ _ _ hjp, supp_prod]
      exact Finset.union_subset
        (Finset.union_subset hh' (((supp_snd_sub hF.part).trans hDG))) (hfD.trans hDG)
    obtain ⟨p', hg₀, hdisj, -, hL''⟩ := Gives.proof_unframe hW hsemL hn0.unfold hjp hsp hL hg
    rcases hdisj with ⟨rfl, hj''⟩ | ⟨⟨Qf, rfl⟩, rfl⟩
    · exact Or.inl ⟨Q, Sp, p', rfl, rfl, hj'', hfD.trans (hDG.trans hg.subset), hL'',
        hn r .main G' p' hg₀⟩
    · exact Or.inr (hn r (.child Qf) G' p'' hg₀)

end Machine

end SSA
