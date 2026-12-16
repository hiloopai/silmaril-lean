module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolClosed6

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed6.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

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

/-- For a machine that invents no name, the names that a run made, among those of its result and
its last state, are the names that were not known at the start. -/
theorem RunG.res_eqRev (hI : M.NoInvent) (hR : RelRev M sem t₀ g D σs w σ) (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') :=
  RunG.proof_res_eqRev hI hR hw hrun h0 hout hF'

/-! ## Closed programs -/

/-- **(P5), the results.**  Let `c` be safe with the part `k`, let the pool of the one thread `t₀` with
`c` and `k` and the empty table fit `g`, with the state `w`, and let the names of `w` be known.  For a
machine that invents no name, the outcomes of the runs of the scheduler from `w` that exit are
`νB. (x, w')`, for what the pool shows by `Ends` beside the environment that does not move: a pool
with no thread, with `x` for the main thread in the outbox, and with the whole `w'`.  `B` is the
names of `(x, w')` that were not known at the start. -/
theorem exitsTo_closed_iff_endsRev (hE : M.Equivariant) (hI : M.NoInvent)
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
        o = Res.mk (supp (x, w') \ D) (x, w') :=
  proof_exitsTo_closed_iff_endsRev hE hI hs hF hτ ht₀ hw

/-- **(P5), divergence.**  Let `c` be safe with the part `k`, and let the pool of the one thread `t₀`
with `c` and `k` and the empty table fit `g`, with the state `w`.  A run of the scheduler from `w`
diverges exactly if the pool has `DivAt` beside the environment that does not move. -/
theorem diverges_closed_iff_divAtRev (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivAt M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit
        PUnit.unit := by
  rw [divAt_still_iff]
  exact diverges_closed_iffRev hE hs hF hτ ht₀

end Pool

end SSA
