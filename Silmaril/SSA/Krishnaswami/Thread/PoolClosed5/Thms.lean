module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolClosed5

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed5.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of a closed program fits `g`, with the whole `k · g`, if the whole has no token. -/
theorem fitsAt_closed {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (h : Join k g (w, (emp : Tok 𝔸 Fml))) :
    FitsAt sem (Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X) g (w, (emp : Tok 𝔸 Fml)) :=
  proof_fitsAt_closed h

/-! ## Runs -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run of runs is a run. -/
theorem RunG.of_chain {a a' : Finset 𝔸 × Cfg 𝔸 S W Fml X} {B : Finset 𝔸}
    (h : Machine.Chain (fun a B a' => RunG M sem g a.1 a.2 B a'.1 a'.2) a B a') :
    RunG M sem g a.1 a.2 B a'.1 a'.2 :=
  RunG.proof_of_chain h

namespace Corr

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- If the scheduler is done with `x`, and the pool has no thread, the outbox has `x` for the main
thread. -/
theorem out_of_done (hc : Corr t₀ D σs σ) {x : X} (hdone : σs.Done x) (h0 : σ.pool.dom = ∅) :
    ∃ p : Part 𝔸 W Fml, σ.out.val t₀ = some (x, p) :=
  proof_out_of_done hc hdone h0

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- If the pool has no thread, and the outbox has `x` for the main thread, the scheduler is done
with `x`. -/
theorem done_of_out (hc : Corr t₀ D σs σ) {x : X} {p : Part 𝔸 W Fml} (h0 : σ.pool.dom = ∅)
    (hout : σ.out.val t₀ = some (x, p)) : σs.Done x :=
  proof_done_of_out hc h0 hout

end Corr

namespace Rel

/-- The pool of a closed program is related to the first state of the scheduler, if the tree is
safe with its part. -/
theorem init {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    Rel M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  proof_init hs hF hτ ht₀

/-- A run of the pool beside `g` is a run of the scheduler, to a related configuration. -/
theorem run_back {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), Rel M sem t₀ g D σs w σ →
      ∃ σs' w', Rel M sem t₀ g D' σs' w' σ' ∧ ∀ x, σs'.Done x → M.PoolExits σs w B x w' :=
  proof_run_back hrun

/-- A run of the scheduler that diverges is a pool beside `g` that goes on for ever, or comes to a
thread at `⊥`. -/
theorem divG (hE : M.Equivariant) (hR : Rel M sem t₀ g D σs w σ)
    (hdiv : M.withSched.Diverges (run σs) w) : DivG M sem g D σ :=
  proof_divG hE hR hdiv

/-- A pool beside `g` that goes on for ever, or comes to a thread at `⊥`, is a pool of the
scheduler that diverges. -/
theorem poolDiverges (hR : Rel M sem t₀ g D σs w σ) (hdiv : DivG M sem g D σ) :
    M.PoolDiverges σs w :=
  proof_poolDiverges hR hdiv

end Rel

/-! ## Closed programs -/

/-- **Closed programs, the results.**  Let `c` be safe with the part `k`, and let the pool of `c`
with `k` fit `g`, with the state `w`.  The outcomes of the runs of the scheduler from `w` that exit
are those of the runs of the pool beside `g` that end with no thread, with the result of the main
thread in the outbox, and with the whole of the pool for the state. -/
theorem exitsTo_closed_iff (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D (Cfg.closed t₀ c k) B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') :=
  proof_exitsTo_closed_iff hE hs hF hτ ht₀

/-- **Closed programs, divergence.**  Let `c` be safe with the part `k`, and let the pool of `c` with
`k` fit `g`, with the state `w`.  A run of the scheduler from `w` diverges exactly if the pool beside
`g` goes on for ever, or comes to a pool with a thread at `⊥`. -/
theorem diverges_closed_iff (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivG M sem g D (Cfg.closed t₀ c k) := by
  have hR := Rel.init (M := M) hs hF hτ ht₀
  exact ⟨fun h => hR.divG hE h, fun h => Machine.diverges_of_poolDiverges hE (hR.poolDiverges h)⟩

end Pool

end SSA
