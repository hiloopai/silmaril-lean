module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Thread.World.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdequacy.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem proof_supp_whole_closed {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hc : Supports (↑D : Set 𝔸) c)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) : supp w ⊆ D :=
  Known.supp_whole (E := Env.still X g) (q := PUnit.unit)
    ((start_still hg ht₀ hk).known hc) hF

theorem proof_runs_whole_closed {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hc : Supports (↑D : Set 𝔸) c)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) : τ.2.2.dom ⊆ D := by
  have hK := (start_still (X := X) hg ht₀ hk).known hc
  have h1 : supp ((w, τ) : Part 𝔸 W Fml) ⊆ D := supp_subset (Cfg.supports_prod hK.pool
    (supports_iff_supp.2 (hK.env.supp_part subset_rfl hK.state)) hF.prod)
  have h2 : supp (𝔸 := 𝔸) ((w, τ) : Part 𝔸 W Fml) = supp w ∪ (supp τ.1 ∪ (supp τ.2.1 ∪ supp τ.2.2)) := by
    rw [supp_prod, supp_prod, supp_prod]
  rw [h2] at h1
  exact (FMap.dom_subset_supp _).trans ((Finset.subset_union_right.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)).trans h1)

theorem LeS.proof_exitsTo_closed (hE : M.Equivariant) (hI : M.NoInvent)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : Le M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o := by
  have hw := proof_supp_whole_closed hle.safe.supports hF ht₀ hg hk
  have hτ := proof_runs_whole_closed hle.safe.supports hF ht₀ hg hk
  obtain ⟨σ', x, p, w', τ', hends, hout, hF', rfl⟩ :=
    (exitsTo_closed_iff_ends hE hI hle.safe hF hτ ht₀ hw).1 ho
  exact (exitsTo_closed_iff_ends hE hI hle.safe' (fitsAt_one_iff.1 hF) hτ ht₀ hw).2
    ⟨σ', x, p, w', τ', hle.shows.ends (Env.still X g) D PUnit.unit t₀ _ none subset_rfl
      (start_still hg ht₀ hk) (stopOk_empty none) ⟨_, hF⟩ σ' PUnit.unit hends, hout, hF', rfl⟩

theorem LeS.proof_diverges_closed (hE : M.Equivariant)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : Le M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hd : M.withSched.Diverges (run (St.init (Tree.forget c))) w) :
    M.withSched.Diverges (run (St.init (Tree.forget c'))) w := by
  have hτ := proof_runs_whole_closed hle.safe.supports hF ht₀ hg hk
  exact (diverges_closed_iff_divAt hE hle.safe' (fitsAt_one_iff.1 hF) hτ ht₀).2
    (hle.shows.divAt (Env.still X g) D PUnit.unit t₀ _ none subset_rfl (start_still hg ht₀ hk)
      (stopOk_empty none) ⟨_, hF⟩ PUnit.unit
      ((diverges_closed_iff_divAt hE hle.safe hF hτ ht₀).1 hd))

theorem proof_safeD_not_faults [Nonempty Fml] (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {h g₀ : W} (hs : SafeRet M sem D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hj : Join h g₀ w) : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  have hQ : (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (Set.univ : Set (X × Part 𝔸 W Fml))) =
      retPost False Set.univ := by
    funext O D
    ext y
    simp [retPost]
  have hT := Machine.SafeD.safeT (tot := False) (fun hf => hf) (fun _ => 0) hs ⊤ ∅
  rw [hQ] at hT
  have htr := Machine.run_triple_safeT (M := M) (tot := False) (sem := sem) (lvl := fun _ => 0)
    (𝒬 := Set.univ) hE hW1 (s𝒬 := ∅) (fun _ _ => Set.smul_set_univ) (Pre := {h})
    (c := Tree.forget c) fun h' hh' => by
      obtain rfl : h' = h := hh'
      exact ⟨D, hh, hT⟩
  exact (htr h rfl g₀ w hj).1

theorem proof_out_eq_some {c₀ : Tree (schedSig 𝔸 S).R X}
    (hf : ¬ M.withSched.Faults c₀ w) :
    M.withSched.out c₀ w = some {o | (∃ r, M.withSched.ExitsTo c₀ w r ∧ o = some r) ∨
      (M.withSched.Diverges c₀ w ∧ o = none)} := by
  simp only [Machine.out, hf, ↓reduceIte]
  congr 1
  ext o
  constructor
  · rintro (⟨B, x, w', hex, rfl⟩ | h)
    · exact Or.inl ⟨_, ⟨B, x, w', hex, rfl⟩, rfl⟩
    · exact Or.inr h
  · rintro (⟨r, ⟨B, x, w', hex, rfl⟩, rfl⟩ | h)
    · exact Or.inl ⟨B, x, w', hex, rfl⟩
    · exact Or.inr h

theorem Le.proof_out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hle : Le M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧ O ⊆ O' := by
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hD : D ⊆ insert t₀ D := Finset.subset_insert _ _
  have hle' := Le.mono hle hD
  have ht₀ : t₀ ∈ insert t₀ D := Finset.mem_insert_self _ _
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh.trans hD
  have hg' : supp ((g₀, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hg.trans hD
  have hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
      ((g₀, emp) : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
      (g := ((g₀, emp) : Part 𝔸 W Fml)) ⟨hj, join_emp _⟩
  refine ⟨_, _, proof_out_eq_some (proof_safeD_not_faults hE hW1 hle.safe hh hj),
    proof_out_eq_some (proof_safeD_not_faults hE hW1 hle.safe' hh hj), ?_⟩
  rintro o (⟨r, hr, rfl⟩ | ⟨hd, rfl⟩)
  · exact Or.inl ⟨r, LeS.proof_exitsTo_closed hE hI hle' hF ht₀ hg' hk hr, rfl⟩
  · exact Or.inr ⟨LeS.proof_diverges_closed hE hle' hF ht₀ hg' hk hd, rfl⟩

theorem Equiv.proof_out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (heq : Equiv M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  obtain ⟨O, O', h1, h2, h12⟩ := Le.proof_out_closed hE hI hW1 heq.1 hh hg hj
  obtain ⟨O₁, O₁', h3, h4, h34⟩ := Le.proof_out_closed hE hI hW1 heq.2 hh hg hj
  obtain rfl : O' = O₁ := Option.some.inj (h2.symm.trans h3)
  obtain rfl : O = O₁' := Option.some.inj (h1.symm.trans h4)
  exact ⟨by rw [h1, h2, Set.Subset.antisymm h12 h34], proof_safeD_not_faults hE hW1 heq.1.safe hh hj⟩

end Pool

end SSA
