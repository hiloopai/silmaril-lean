module

public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdequacy.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

theorem ShowsFinS.proof_exitsTo_closedRev (hE : M.Equivariant) (hI : M.NoInvent)
    {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hs' : M.SafeDRev sem Q' (fun _ => ∅) D c' k)
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o := by
  have hw := supp_whole_closed hs.supports hF ht₀ hg hk
  have hτ := runs_whole_closed hs.supports hF ht₀ hg hk
  obtain ⟨σ', x, p, w', τ', hends, hout, hF', rfl⟩ :=
    (exitsTo_closed_iff_endsRev hE hI hs hF hτ ht₀ hw).1 ho
  exact (exitsTo_closed_iff_endsRev hE hI hs' (fitsAt_one_iff.1 hF) hτ ht₀ hw).2
    ⟨σ', x, p, w', τ', hsh.ends (Env.still X g) D PUnit.unit t₀ _ none hsD
      (start_still hg ht₀ hk) (stopOk_empty none) ⟨_, hF⟩ σ' PUnit.unit hends, hout, hF', rfl⟩

theorem LeSRev.proof_exitsTo_closed (hE : M.Equivariant) (hI : M.NoInvent)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRev M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  ShowsFinS.proof_exitsTo_closedRev hE hI hle.safe hle.safe' hle.shows.finRev subset_rfl hF ht₀ hg hk ho

theorem LeSRev.proof_diverges_closed (hE : M.Equivariant)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRev M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hd : M.withSched.Diverges (run (St.init (Tree.forget c))) w) :
    M.withSched.Diverges (run (St.init (Tree.forget c'))) w := by
  have hτ := runs_whole_closed hle.safe.supports hF ht₀ hg hk
  exact (diverges_closed_iff_divAtRev hE hle.safe' (fitsAt_one_iff.1 hF) hτ ht₀).2
    (hle.shows.divAt (Env.still X g) D PUnit.unit t₀ _ none subset_rfl (start_still hg ht₀ hk)
      (stopOk_empty none) ⟨_, hF⟩ PUnit.unit
      ((diverges_closed_iff_divAtRev hE hle.safe hF hτ ht₀).1 hd))

theorem proof_safeD_not_faultsRev [Nonempty Fml] (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {h g₀ : W} (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hj : Join h g₀ w) : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  have hQ : (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (Set.univ : Set (X × Part 𝔸 W Fml))) =
      retPost False Set.univ := by
    funext O D
    ext y
    simp [retPost]
  have hT := Machine.SafeDRev.safeT (tot := False) (fun hf => hf) (fun _ => 0) hs ⊤ ∅
  rw [hQ] at hT
  have htr := Machine.run_triple_safeT (M := M) (tot := False) (sem := sem) (lvl := fun _ => 0)
    (𝒬 := Set.univ) hE hW1 (s𝒬 := ∅) (fun _ _ => Set.smul_set_univ) (Pre := {h})
    (c := Tree.forget c) fun h' hh' => by
      obtain rfl : h' = h := hh'
      exact ⟨D, hh, hT⟩
  exact (htr h rfl g₀ w hj).1

theorem LeRev.proof_out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hle : LeRev M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧ O ⊆ O' := by
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hD : D ⊆ insert t₀ D := Finset.subset_insert _ _
  have hle' := LeRev.mono hle hD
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
  refine ⟨_, _, out_eq_some (proof_safeD_not_faultsRev hE hW1 hle.safe hh hj),
    out_eq_some (proof_safeD_not_faultsRev hE hW1 hle.safe' hh hj), ?_⟩
  rintro o (⟨r, hr, rfl⟩ | ⟨hd, rfl⟩)
  · exact Or.inl ⟨r, LeSRev.proof_exitsTo_closed hE hI hle' hF ht₀ hg' hk hr, rfl⟩
  · exact Or.inr ⟨LeSRev.proof_diverges_closed hE hle' hF ht₀ hg' hk hd, rfl⟩

theorem EquivRev.proof_out_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (heq : EquivRev M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.out (run (St.init (Tree.forget c))) w =
        M.withSched.out (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  obtain ⟨O, O', h1, h2, h12⟩ := LeRev.proof_out_closed hE hI hW1 heq.1 hh hg hj
  obtain ⟨O₁, O₁', h3, h4, h34⟩ := LeRev.proof_out_closed hE hI hW1 heq.2 hh hg hj
  obtain rfl : O' = O₁ := Option.some.inj (h2.symm.trans h3)
  obtain rfl : O = O₁' := Option.some.inj (h1.symm.trans h4)
  exact ⟨by rw [h1, h2, Set.Subset.antisymm h12 h34], proof_safeD_not_faultsRev hE hW1 heq.1.safe hh hj⟩

end Pool

end SSA
