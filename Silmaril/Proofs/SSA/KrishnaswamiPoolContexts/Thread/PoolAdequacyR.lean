module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacyR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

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

theorem LeR.proof_blocked_closed (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hs : SafeRetRev M sem D c k) (hs' : SafeRetRev M sem D c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hnf : ¬ M.withSched.Faults (run (St.init (Tree.forget c'))) w)
    (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    M.withSched.Blocked (run (St.init (Tree.forget c'))) w := by
  have hτ := runs_whole_closed hs.supports hF ht₀ hg hk
  exact blocked_of_stuckAt_closed hE hnb hs' (fitsAt_one_iff.1 hF) hτ ht₀ hnf
    (hle.stuck (Env.still X g) D PUnit.unit t₀ _ none subset_rfl (start_still hg ht₀ hk)
      (stopOk_empty none) ⟨_, hF⟩ PUnit.unit (stuckAt_of_blocked_closed hE hnb hs hF hτ ht₀ hb))

theorem LeRet.proof_outPlus_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (hle : LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    OutLe (M.withSched.outPlus (run (St.init (Tree.forget c))) w)
      (M.withSched.outPlus (run (St.init (Tree.forget c'))) w) := by
  have hL : LeRev M sem D c c' ((h, emp) : Part 𝔸 W Fml) := hle.leS hs hs'
  obtain ⟨O, O', h1, h2, h12⟩ := LeRev.out_closed hE hI hW1 hL hh hg hj
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hD : D ⊆ insert t₀ D := Finset.subset_insert _ _
  have hL' := LeRev.mono hL hD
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
  refine ⟨_, _, by rw [Machine.outPlus, h1]; rfl, by rw [Machine.outPlus, h2]; rfl, ?_⟩
  rintro o (⟨r, hr, rfl⟩ | ⟨hb, rfl⟩)
  · exact Or.inl ⟨r, h12 hr, rfl⟩
  · exact Or.inr ⟨LeR.proof_blocked_closed hE hnb (LeR.mono hle hD) hL'.safe hL'.safe' hF ht₀ hg' hk
      (safeD_not_faultsRev hE hW1 hs' hh hj) hb, rfl⟩

theorem EquivRet.proof_outPlus_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (heq : EquivRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.outPlus (run (St.init (Tree.forget c))) w =
        M.withSched.outPlus (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  obtain ⟨O, O', h1, h2, h12⟩ := LeRet.proof_outPlus_closed hE hI hW1 hnb heq.1 hs hs' hh hg hj
  obtain ⟨O₁, O₁', h3, h4, h34⟩ := LeRet.proof_outPlus_closed hE hI hW1 hnb heq.2 hs' hs hh hg hj
  obtain rfl : O' = O₁ := Option.some.inj (h2.symm.trans h3)
  obtain rfl : O = O₁' := Option.some.inj (h1.symm.trans h4)
  exact ⟨by rw [h1, h2, Set.Subset.antisymm h12 h34], safeD_not_faultsRev hE hW1 hs hh hj⟩

section Holes

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

theorem Fill.proof_ctxLeR [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') : Fill.CtxLeR M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    LeRet.proof_outPlus_closed hE hI hW hnb
      (HoledRev.leR hW hM hE hI hsem (fun _ _ _ => subset_rfl) hr hr' hle hΦ hs)
      ((hΦ.safe hr hs).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((hΦ.safe hr' hs).conseq (fun _ _ _ => trivial) fun _ => subset_rfl) hh hg hj⟩

theorem Fill.proof_ctxEqR [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') : Fill.CtxEqR M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    (EquivRet.proof_outPlus_closed hE hI hW hnb
      (HoledRev.equivR hW hM hE hI hsem (fun _ _ _ => subset_rfl) hr hr' heq hΦ hs)
      ((hΦ.safe hr hs).conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
      ((hΦ.safe hr' hs).conseq (fun _ _ _ => trivial) fun _ => subset_rfl) hh hg hj).1⟩

end Holes

end Pool

end SSA
