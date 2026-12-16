module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed4.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolClosed5

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed5.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace RelRev

/-- The pool of a closed program is related to the first state of the scheduler, if the tree is
safe with its part. -/
theorem init {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    RelRev M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  proof_init hs hF hτ ht₀

/-- A run of the pool beside `g` is a run of the scheduler, to a related configuration. -/
theorem run_back {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), RelRev M sem t₀ g D σs w σ →
      ∃ σs' w', RelRev M sem t₀ g D' σs' w' σ' ∧ ∀ x, σs'.Done x → M.PoolExits σs w B x w' :=
  proof_run_back hrun

/-- A run of the scheduler that diverges is a pool beside `g` that goes on for ever, or comes to a
thread at `⊥`. -/
theorem divG (hE : M.Equivariant) (hR : RelRev M sem t₀ g D σs w σ)
    (hdiv : M.withSched.Diverges (run σs) w) : DivG M sem g D σ :=
  proof_divG hE hR hdiv

/-- A pool beside `g` that goes on for ever, or comes to a thread at `⊥`, is a pool of the
scheduler that diverges. -/
theorem poolDiverges (hR : RelRev M sem t₀ g D σs w σ) (hdiv : DivG M sem g D σ) :
    M.PoolDiverges σs w :=
  proof_poolDiverges hR hdiv

end RelRev

/-! ## Closed programs -/

/-- **Closed programs, the results.**  Let `c` be safe with the part `k`, and let the pool of `c`
with `k` fit `g`, with the state `w`.  The outcomes of the runs of the scheduler from `w` that exit
are those of the runs of the pool beside `g` that end with no thread, with the result of the main
thread in the outbox, and with the whole of the pool for the state. -/
theorem exitsTo_closed_iffRev (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D (Cfg.closed t₀ c k) B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') :=
  proof_exitsTo_closed_iffRev hE hs hF hτ ht₀

/-- **Closed programs, divergence.**  Let `c` be safe with the part `k`, and let the pool of `c` with
`k` fit `g`, with the state `w`.  A run of the scheduler from `w` diverges exactly if the pool beside
`g` goes on for ever, or comes to a pool with a thread at `⊥`. -/
theorem diverges_closed_iffRev (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivG M sem g D (Cfg.closed t₀ c k) := by
  have hR := RelRev.init (M := M) hs hF hτ ht₀
  exact ⟨fun h => hR.divG hE h, fun h => Machine.diverges_of_poolDiverges hE (hR.poolDiverges h)⟩

end Pool

end SSA
