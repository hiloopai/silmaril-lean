module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosedStuckRuns.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacy.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem _root_.SSA.Pool.ShowsFinS.proof_exitsTo_closed_of_rel (hE : M.Equivariant) (hI : M.NoInvent)
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (hR' : RelRuns M sem t₀ g D (St.init (Tree.forget c')) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c' k none))
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o := by
  have hw := supp_whole_closed
    (hR.valid.sound.here.sup t₀ c k (FMap.val_single_self _ _)) hF ht₀ hg hk
  obtain ⟨σ', x, p, w', τ', hends, hout, hF', rfl⟩ :=
    (exitsTo_closed_iff_ends_of_rel hE hI hR hw).1 ho
  exact (exitsTo_closed_iff_ends_of_rel hE hI hR' hw).2
    ⟨σ', x, p, w', τ', hsh.ends (SSA.Pool.Env.still X g) D PUnit.unit t₀ _ none hsD
      (start_still hg ht₀ hk) (stopOk_empty none) ⟨_, hF⟩ σ' PUnit.unit hends, hout, hF', rfl⟩

theorem _root_.SSA.ClosedRuns.SC.Pool.ShowsFinS.proof_exitsTo_closed (hE : M.Equivariant)
    (hI : M.NoInvent)
    {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hs' : M.SafeDRev sem Q' (fun _ => ∅) D c' k)
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o := by
  have hτ := runs_whole_closed hs.supports hF ht₀ hg hk
  exact ShowsFinS.proof_exitsTo_closed_of_rel hE hI (ClosedRuns.SC.Pool.Rel.init (M := M) hs hF hτ ht₀).toRuns
    (ClosedRuns.SC.Pool.Rel.init (M := M) hs' (fitsAt_one_iff.1 hF) hτ ht₀).toRuns hsh hsD hF ht₀ hg hk ho

theorem _root_.SSA.Pool.ShowsFinS.proof_exitsTo_closed_runs (hW : NomSepAlg.W1 𝔸 W)
    (hE : M.Equivariant)
    (hI : M.NoInvent) {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c k) (hs' : ValidRuns M sem Q' (fun _ => ∅) D c' k)
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o := by
  have hτ := runs_whole_closed hs.sup hF ht₀ hg hk
  exact ShowsFinS.proof_exitsTo_closed_of_rel hE hI (hs.relRuns_closed hW hF hτ ht₀ hg hk)
    (hs'.relRuns_closed hW (fitsAt_one_iff.1 hF) hτ ht₀ hg hk) hsh hsD hF ht₀ hg hk ho

theorem proof_validRuns_not_faults (hW1 : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {h g₀ : W}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hj : Join h g₀ w) : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  obtain ⟨t₀, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  have hD : D ⊆ insert t₀ (D ∪ supp g₀) :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have ht₀ : t₀ ∈ insert t₀ (D ∪ supp g₀) := Finset.mem_insert_self _ _
  have hk : supp ((h, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ supp g₀) := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh.trans hD
  have hg' : supp ((g₀, emp) : Part 𝔸 W Fml) ⊆ insert t₀ (D ∪ supp g₀) := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c ((h, emp) : Part 𝔸 W Fml) none)
      ((g₀, emp) : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed (t₀ := t₀) (c := c) (k := ((h, emp) : Part 𝔸 W Fml))
      (g := ((g₀, emp) : Part 𝔸 W Fml)) ⟨hj, join_emp _⟩
  have hs' := hs.mono hD
  exact not_faults_closed_runs hW1 hE hs' hF (runs_whole_closed hs'.sup hF ht₀ hg' hk) ht₀ hg' hk

end SC.Pool

end SSA
