module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosedStuck.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}

/-- A run of the pool to a deadlock has a number of steps. -/
theorem PoolDeadlocks.deadN (h : PoolDeadlocks M σ w) : ∃ n, PoolDeadN M n σ w :=
  PoolDeadlocks.proof_deadN h

/-- The runs of the pool to a deadlock in `n` steps are equivariant. -/
theorem PoolDeadN.smul (hE : M.Equivariant) {n : ℕ} (h : PoolDeadN M n σ w) (π : FinPerm 𝔸) :
    PoolDeadN M n (π • σ) (π • w) :=
  PoolDeadN.proof_smul hE h π

/-- A run of the pool to a deadlock is a run of `T` to a state related to one that is stuck, if each
step of the pool whose names avoid what `T` knows is a step of `T`. -/
theorem PoolDeadlocks.chain (hE : M.Equivariant) {α : Type*} (R : St 𝔸 S X → W → α → Prop)
    (F : α → Finset 𝔸) (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (σ : St 𝔸 S X) (w : W) (a : α) (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W),
      R σ w a → PoolStep M σ w B σ' w' → Disjoint B (F a) → ∃ a', T a B a' ∧ R σ' w' a')
    {a : α} (h : PoolDeadlocks M σ w) (hR : R σ w a) :
    ∃ (B₁ : Finset 𝔸) (σ₁ : St 𝔸 S X) (w₁ : W) (a₁ : α),
      Chain T a B₁ a₁ ∧ R σ₁ w₁ a₁ ∧ PoolStuck M σ₁ w₁ :=
  PoolDeadlocks.proof_chain hE R F T hstep h hR

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of a closed program: the main thread has no run token. -/
theorem mainOk_closed (c : Tree (thrSigF 𝔸 Fml S).R X) (k : Part 𝔸 W Fml) :
    MainOk t₀ (Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X) :=
  proof_mainOk_closed c k

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step keeps it: a thread with no run token does not stop, and the step gives a run token to
the thread that it makes. -/
theorem Step.mainOk {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (ht : t₀ ∉ B)
    (hm : MainOk t₀ σ) : MainOk t₀ σ' :=
  Step.proof_mainOk h ht hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step beside `g` keeps it, if the id of the main thread is known. -/
theorem GStep.mainOk {B : Finset 𝔸} (h : GStep M sem g D σ B D' σ') (ht : t₀ ∈ D)
    (hm : MainOk t₀ σ) : MainOk t₀ σ' :=
  GStep.proof_mainOk h ht hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run beside `g` keeps it, if the id of the main thread is known. -/
theorem RunG.mainOk {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') (ht : t₀ ∈ D)
    (hm : MainOk t₀ σ) : MainOk t₀ σ' :=
  RunG.proof_mainOk h ht hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run beside `g` is no run, or it has a first step. -/
theorem RunG.first {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') :
    (D' = D ∧ σ' = σ) ∨ ∃ B₁ D₁ σ₁, GStep M sem g D σ B₁ D₁ σ₁ :=
  RunG.proof_first h

namespace RelRev

/-- **Where no thread of the scheduler is enabled, the pool comes to a pool with no step**, by steps
that the scheduler does not see. -/
theorem settle (hR : RelRev M sem t₀ g D σs w σ) (hno : ∀ i, ¬ σs.Enabled i) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRev M sem t₀ g D' σs w σ' ∧
      ∀ B D'' σ'', ¬ GStep M sem g D' σ' B D'' σ'' :=
  proof_settle hR hno

/-- A run of the pool beside `g` is a run of the pool of the scheduler, to a related
configuration. -/
theorem run_reaches {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), RelRev M sem t₀ g D σs w σ →
      ∃ σs' w', RelRev M sem t₀ g D' σs' w' σ' ∧ M.PoolReaches σs w σs' w' :=
  proof_run_reaches hrun

/-- **Where the pool beside `g` has no step and no thread at `⊥`, no thread of the scheduler is
enabled**, if the scheduler has no fault there and no action of the machine is blocked.  An enabled
thread is at `⊥`, or it has a step with names that are not known, which is a step of the pool beside
`g` (`RelRev.forward`), or it faults. -/
theorem not_enabled (hnb : ∀ a w, M.step a w ≠ some ∅) (hR : RelRev M sem t₀ g D σs w σ)
    (hnf : ¬ M.PoolFault σs w) (hbot : ¬ σ.AtBot)
    (hno : ∀ B D' σ', ¬ GStep M sem g D σ B D' σ') (i : Thr 𝔸) : ¬ σs.Enabled i :=
  proof_not_enabled hnb hR hnf hbot hno i

end RelRev

/-! ## Closed programs -/

section Closed

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}

/-- **(P5), the deadlocks, from the scheduler.**  Let `c` be safe with the part `k`, and let the pool of
the one thread `t₀` with `c` and `k` and the empty table fit `g`, with the state `w`.  For a machine none
of whose actions is blocked, if a run of the scheduler from `w` is blocked then the pool is stuck
beside the environment that does not move. -/
theorem stuckAt_of_blocked_closed (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    StuckAt M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit
      PUnit.unit :=
  proof_stuckAt_of_blocked_closed hE hnb hs hF hτ ht₀ hb

/-- **(P5), the deadlocks, to the scheduler.**  With the hypotheses of `stuckAt_of_blocked_closed`, and
no run of the scheduler from `w` that faults: if the pool is stuck beside the environment that does
not move, a run of the scheduler from `w` is blocked. -/
theorem blocked_of_stuckAt_closed (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hnf : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w)
    (hst : StuckAt M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w :=
  proof_blocked_of_stuckAt_closed hE hnb hs hF hτ ht₀ hnf hst

/-- **(P5), the deadlocks.**  Let `c` be safe with the part `k`, let the pool of the one thread `t₀` with
`c` and `k` and the empty table fit `g`, with the state `w`, and let no run of the scheduler from `w`
fault.  For a machine none of whose actions is blocked, a run of the scheduler from `w` is blocked
exactly if the pool is stuck beside the environment that does not move. -/
theorem blocked_closed_iff_stuckAt (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hnf : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      StuckAt M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit
        PUnit.unit :=
  ⟨stuckAt_of_blocked_closed hE hnb hs hF hτ ht₀,
    blocked_of_stuckAt_closed hE hnb hs hF hτ ht₀ hnf⟩

end Closed

end Pool

end SSA
