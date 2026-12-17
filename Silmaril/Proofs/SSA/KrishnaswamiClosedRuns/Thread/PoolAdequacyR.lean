module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Defs
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacyR.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

universe u

namespace SSA.V4b3f8f5b

open Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

theorem Machine.proof_out_eq_map_outPlus {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X] (c : Tree S.R X) (w : W) :
    M.out c w = (M.outPlus c w).map fun O => {r | some r ∈ O} := by
  unfold Machine.outPlus
  cases M.out c w with
  | none => rfl
  | some O =>
    refine congrArg some (Set.ext fun r => ⟨fun h => Or.inl ⟨r, h, rfl⟩, ?_⟩)
    rintro (⟨r', hr', e⟩ | ⟨-, e⟩)
    · exact Option.some.inj e ▸ hr'
    · cases e

namespace SC.Pool

open SSA.SC.Pool (validRuns_not_faults diverges_closed_iff_divAt_runs
  blocked_of_stuckAt_closed_runs stuckAt_of_blocked_closed_runs)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem LeR.proof_exitsTo_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  ShowsFinS.exitsTo_closed_runs hW hE hI hle.valid hle.valid' hle.shows.fin subset_rfl hF ht₀ hg
    hk ho

theorem LeR.proof_diverges_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hd : M.withSched.Diverges (run (St.init (Tree.forget c))) w) :
    M.withSched.Diverges (run (St.init (Tree.forget c'))) w := by
  have hτ := runs_whole_closed hle.valid.sup hF ht₀ hg hk
  exact (diverges_closed_iff_divAt_runs hW hE hle.valid' (fitsAt_one_iff.1 hF) hτ ht₀ hg hk).2
    (hle.shows.divAt (SSA.Pool.Env.still X g) D PUnit.unit t₀ _ none subset_rfl (start_still hg ht₀ hk)
      (stopOk_empty none) ⟨_, hF⟩ PUnit.unit
      ((diverges_closed_iff_divAt_runs hW hE hle.valid hF hτ ht₀ hg hk).1 hd))

theorem LeR.proof_blocked_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hnb : ∀ a w, M.step a w ≠ some ∅)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    M.withSched.Blocked (run (St.init (Tree.forget c'))) w := by
  have hτ := runs_whole_closed hle.valid.sup hF ht₀ hg hk
  exact blocked_of_stuckAt_closed_runs hW hE hnb hle.valid' (fitsAt_one_iff.1 hF) hτ ht₀ hg hk
    (hle.stuck (SSA.Pool.Env.still X g) D PUnit.unit t₀ _ none subset_rfl (start_still hg ht₀ hk)
      (stopOk_empty none) ⟨_, hF⟩ PUnit.unit
      (stuckAt_of_blocked_closed_runs hW hE hnb hle.valid hF hτ ht₀ hg hk hb))

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in

private theorem closed_setup {h g₀ : W} (t₀ : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D ∧
      supp ((g₀, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D ∧
      FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
        ((g₀, emp) : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) := by
  have hD : D ⊆ insert t₀ D := Finset.subset_insert _ _
  refine ⟨?_, ?_, fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
    (g := ((g₀, emp) : Part 𝔸 W Fml)) ⟨hj, join_emp _⟩⟩
  · rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh.trans hD
  · rw [supp_prod, supp_emp, Finset.union_empty]
    exact hg.trans hD

theorem LeRet.proof_out_closed_runs (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {h g₀ : W} (hle : LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧ O ⊆ O' := by
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hle' := LeR.mono hle (Finset.subset_insert t₀ D)
  have ht₀ : t₀ ∈ insert t₀ D := Finset.mem_insert_self _ _
  obtain ⟨hk, hg', hF⟩ := closed_setup (sem := sem) t₀ c hh hg hj
  refine ⟨_, _, out_eq_some (validRuns_not_faults hW1 hE hle.valid hh hj),
    out_eq_some (validRuns_not_faults hW1 hE hle.valid' hh hj), ?_⟩
  rintro o (⟨r, hr, rfl⟩ | ⟨hd, rfl⟩)
  · exact Or.inl ⟨r, LeR.proof_exitsTo_closed_runs hW1 hE hI hle' hF ht₀ hg' hk hr, rfl⟩
  · exact Or.inr ⟨LeR.proof_diverges_closed_runs hW1 hE hle' hF ht₀ hg' hk hd, rfl⟩

theorem LeRet.proof_outPlus_closed_runs (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (hle : LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    OutLe (M.withSched.outPlus (run (St.init (Tree.forget c))) w)
      (M.withSched.outPlus (run (St.init (Tree.forget c'))) w) := by
  obtain ⟨O, O', h1, h2, h12⟩ := LeRet.proof_out_closed_runs hE hI hW1 hle hh hg hj
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have ht₀ : t₀ ∈ insert t₀ D := Finset.mem_insert_self _ _
  obtain ⟨hk, hg', hF⟩ := closed_setup (sem := sem) t₀ c hh hg hj
  refine ⟨_, _, by rw [Machine.outPlus, h1]; rfl, by rw [Machine.outPlus, h2]; rfl, ?_⟩
  rintro o (⟨r, hr, rfl⟩ | ⟨hb, rfl⟩)
  · exact Or.inl ⟨r, h12 hr, rfl⟩
  · exact Or.inr ⟨LeR.proof_blocked_closed_runs hW1 hE hnb (LeR.mono hle (Finset.subset_insert t₀ D))
      hF ht₀ hg' hk hb, rfl⟩

theorem EquivRet.proof_outPlus_closed_runs (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (heq : EquivRet M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.outPlus (run (St.init (Tree.forget c))) w =
        M.withSched.outPlus (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  obtain ⟨O, O', h1, h2, h12⟩ := LeRet.proof_outPlus_closed_runs hE hI hW1 hnb heq.1 hh hg hj
  obtain ⟨O₁, O₁', h3, h4, h34⟩ := LeRet.proof_outPlus_closed_runs hE hI hW1 hnb heq.2 hh hg hj
  obtain rfl : O' = O₁ := Option.some.inj (h2.symm.trans h3)
  obtain rfl : O = O₁' := Option.some.inj (h1.symm.trans h4)
  exact ⟨by rw [h1, h2, Set.Subset.antisymm h12 h34],
    validRuns_not_faults hW1 hE heq.1.valid hh hj⟩

/-! ## Programs with holes -/

section Holes

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

theorem Fill.CtxLeRuns.proof_ctxLeR (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (h : Fill.CtxLeRuns M sem ty sr r r') : Fill.CtxLeR M sem ty sr r r' :=
  ⟨hr, hr', fun X _ Φ _ D h₀ g w hΦ hs hh hg hj =>
    h.2.2 X Φ (fun _ => Set.univ) D h₀ g w
      (Holed.holedRuns hΦ _ _ (fun _ _ _ => trivial) (fun _ _ _ => subset_rfl) (fun _ => subset_rfl)
        fun _ _ _ => subset_rfl) hs hh hg hj⟩

end Holes

end SC.Pool
end SSA.V4b3f8f5b
