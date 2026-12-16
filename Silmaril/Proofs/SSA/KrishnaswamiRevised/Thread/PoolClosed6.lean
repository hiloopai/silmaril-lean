module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed6.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

theorem RunG.proof_res_eqRev (hI : M.NoInvent) (hR : RelRev M sem t₀ g D σs w σ) (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') := by
  obtain ⟨σs', w'', hR', hex⟩ := RelRev.run_back hrun _ _ hR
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

theorem proof_exitsTo_closed_iff_endsRev (hE : M.Equivariant) (hI : M.NoInvent)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit σ'
          PUnit.unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') := by
  have hR := RelRev.init (M := M) hs hF hτ ht₀
  rw [exitsTo_closed_iffRev hE hs hF hτ ht₀]
  constructor
  · rintro ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF', rfl⟩
    exact ⟨σ', x, p, w', τ', ends_still_iff.2 ⟨h0, B, D', hrun⟩, hout, hF',
      RunG.proof_res_eqRev hI hR hw hrun h0 hout hF'⟩
  · rintro ⟨σ', x, p, w', τ', hends, hout, hF', rfl⟩
    obtain ⟨h0, B, D', hrun⟩ := ends_still_iff.1 hends
    exact ⟨B, D', σ', x, p, w', τ', hrun, h0, hout, hF',
      (RunG.proof_res_eqRev hI hR hw hrun h0 hout hF').symm⟩

end Pool

end SSA
