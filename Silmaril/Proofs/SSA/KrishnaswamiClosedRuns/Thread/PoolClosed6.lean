module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed6.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

theorem _root_.SSA.Pool.RunG.proof_res_eq_runs (hI : M.NoInvent)
    (hR : RelRuns M sem t₀ g D σs w σ) (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') := by
  obtain ⟨σs', w'', hR', hex⟩ := RelRuns.run_back hrun _ _ hR
  obtain ⟨τ'', e⟩ := hR'.whole_eq hF'
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  have hexit := Machine.exits_of_poolExits (hex x (hR'.corr.done_of_out h0 hout))
  have hsup : Supports (↑D : Set 𝔸) (run σs) := fun π hπ => by
    rw [smul_run, hR.corr.supports π hπ]
  have hsub := hexit.supp_subset_union (Machine.withSched_noInvent hI) hsup
  refine Res.mk_congr fun a ha => ?_
  rw [Finset.mem_sdiff]
  constructor
  · exact fun hB => ⟨ha, fun hD => Finset.disjoint_left.1 hrun.disjoint hB hD⟩
  · rintro ⟨-, hD⟩
    rcases Finset.mem_union.1 (hsub ha) with h1 | h1
    · rcases Finset.mem_union.1 h1 with h2 | h2
      · exact (hD h2).elim
      · exact (hD (hw h2)).elim
    · exact h1

theorem proof_exitsTo_closed_iff_ends_of_rel (hE : M.Equivariant) (hI : M.NoInvent)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
          PUnit.unit σ' PUnit.unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') := by
  rw [exitsTo_closed_iff_of_rel hE hR]
  constructor
  · rintro ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF', rfl⟩
    exact ⟨σ', x, p, w', τ', ends_still_iff.2 ⟨h0, B, D', hrun⟩, hout, hF',
      RunG.proof_res_eq_runs hI hR hw hrun h0 hout hF'⟩
  · rintro ⟨σ', x, p, w', τ', hends, hout, hF', rfl⟩
    obtain ⟨h0, B, D', hrun⟩ := ends_still_iff.1 hends
    exact ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF',
      (RunG.proof_res_eq_runs hI hR hw hrun h0 hout hF').symm⟩

theorem _root_.SSA.Pool.ValidRuns.proof_relRuns_closed (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) :
    RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) :=
  RelRuns.init (c := c) (k := k)
    ((hs.valid hW (E := SSA.Pool.Env.still X g) (Finset.Subset.refl D) (start_still hg ht₀ hk)
      (stopOk_empty none) ⟨_, hF⟩).conseq (fun _ _ _ => trivial) fun _ _ _ => trivial)
    hF hτ ht₀

end SC.Pool

end SSA
