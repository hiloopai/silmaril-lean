module

public import Silmaril.SSA.Krishnaswami.Thread.ShowsFinClosed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/ShowsFinClosed.lean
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

theorem proof_exitsTo_closed_of_showsFinRev [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml))
    (h1 : ShowsFinS M sem (fun _ => ∅) D c c' ((h, emp) : Part 𝔸 W Fml))
    (h2 : ShowsFinS M sem (fun _ => ∅) D c' c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    (∀ o, M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
        M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o) ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c'))) w := by
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hD : D ⊆ insert t₀ D := Finset.subset_insert _ _
  have ht₀ : t₀ ∈ insert t₀ D := Finset.mem_insert_self _ _
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh.trans hD
  have hg' : supp ((g₀, emp) : Part 𝔸 W Fml) ⊆ insert t₀ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hg.trans hD
  have hF : ∀ c : Tree (thrSigF 𝔸 Fml S).R X,
      FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
        ((g₀, emp) : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) := fun c =>
    fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
      (g := ((g₀, emp) : Part 𝔸 W Fml)) ⟨hj, join_emp _⟩
  have s := Machine.SafeDRev.weaken hs hD (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl
  have s' := Machine.SafeDRev.weaken hs' hD (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl
  exact ⟨fun o => ⟨ShowsFinS.exitsTo_closedRev hE hI s s' h1 hD (hF c) ht₀ hg' hk,
      ShowsFinS.exitsTo_closedRev hE hI s' s h2 hD (hF c') ht₀ hg' hk⟩,
    safeD_not_faultsRev hE hW1 hs hh hj, safeD_not_faultsRev hE hW1 hs' hh hj⟩

theorem proof_out_exits_closed_of_showsFinRev [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {h g₀ : W}
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml))
    (h1 : ShowsFinS M sem (fun _ => ∅) D c c' ((h, emp) : Part 𝔸 W Fml))
    (h2 : ShowsFinS M sem (fun _ => ∅) D c' c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧
      ∀ r : Res 𝔸 (X × W), some r ∈ O ↔ some r ∈ O' := by
  obtain ⟨he, hf, hf'⟩ := proof_exitsTo_closed_of_showsFinRev hE hI hW1 hs hs' h1 h2 hh hg hj
  refine ⟨_, _, out_eq_some hf, out_eq_some hf', fun r => ?_⟩
  constructor
  · rintro (⟨r', hr, e⟩ | ⟨-, e⟩)
    · obtain rfl : r = r' := Option.some.inj e
      exact Or.inl ⟨r, (he r).1 hr, rfl⟩
    · exact nomatch e
  · rintro (⟨r', hr, e⟩ | ⟨-, e⟩)
    · obtain rfl : r = r' := Option.some.inj e
      exact Or.inl ⟨r, (he r).2 hr, rfl⟩
    · exact nomatch e

end Pool

end SSA
