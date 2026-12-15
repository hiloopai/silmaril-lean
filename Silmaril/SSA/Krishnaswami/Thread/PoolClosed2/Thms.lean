module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolClosed2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

/-- The names that a step of the pool makes are new for the state of the scheduler. -/
theorem PoolStep.disjoint_st (h : PoolStep M σ w B σ' w') : Disjoint B (supp σ) :=
  PoolStep.proof_disjoint_st h

/-- The names that a step of the pool makes are new for the state of the model. -/
theorem PoolStep.disjoint_w (h : PoolStep M σ w B σ' w') : Disjoint B (supp w) :=
  PoolStep.proof_disjoint_w h

/-- The steps of the pool are equivariant. -/
theorem PoolStep.smul (hE : M.Equivariant) (h : PoolStep M σ w B σ' w') (π : FinPerm 𝔸) :
    PoolStep M (π • σ) (π • w) (B.map π.toEmbedding) (π • σ') (π • w') :=
  PoolStep.proof_smul hE h π

/-- A run of the pool that exits has a number of steps. -/
theorem PoolExits.exitsN {x : X} (h : PoolExits M σ w B x w') :
    ∃ n, PoolExitsN M n σ w B x w' :=
  PoolExits.proof_exitsN h

/-- A run of the pool that exits in `n` steps is a run of the pool that exits. -/
theorem PoolExitsN.exits {n : ℕ} {x : X} (h : PoolExitsN M n σ w B x w') :
    PoolExits M σ w B x w' := by
  induction h with
  | done hx => exact .done hx
  | step hs _ ih => exact .step hs ih

/-- The runs of the pool that exit in `n` steps are equivariant. -/
theorem PoolExitsN.smul (hE : M.Equivariant) {n : ℕ} {x : X}
    (h : PoolExitsN M n σ w B x w') (π : FinPerm 𝔸) :
    PoolExitsN M n (π • σ) (π • w) (B.map π.toEmbedding) (π • x) (π • w') :=
  PoolExitsN.proof_smul hE h π

/-- A run of the pool that exits has the outcome of a run of the pool that is a run of `T`, if
each step of the pool whose names avoid what `T` knows is a step of `T`. -/
theorem PoolExits.chain (hE : M.Equivariant) {α : Type*} (R : St 𝔸 S X → W → α → Prop)
    (F : α → Finset 𝔸) (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (σ : St 𝔸 S X) (w : W) (a : α) (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W),
      R σ w a → PoolStep M σ w B σ' w' → Disjoint B (F a) → ∃ a', T a B a' ∧ R σ' w' a')
    {x : X} {a : α} (h : PoolExits M σ w B x w') (hR : R σ w a) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (w₁ : W) (σ₁ : St 𝔸 S X) (a₁ : α),
      Chain T a B₁ a₁ ∧ R σ₁ w₁ a₁ ∧ σ₁.Done x₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) :=
  PoolExits.proof_chain hE R F T hstep h hR

/-- A run of `run σ` that diverges: a thread is at `⊥`, or the pool takes a step whose names avoid
`F`, and `run` of the new state diverges. -/
theorem diverges_run_step (hE : M.Equivariant) (h : M.withSched.Diverges (run σ) w)
    (F : Finset 𝔸) :
    (∃ i, σ.tree i = some ⊥) ∨
      ∃ (B : Finset 𝔸) (σ' : St 𝔸 S X) (w' : W), PoolStep M σ w B σ' w' ∧ Disjoint B F ∧
        M.withSched.Diverges (run σ') w' :=
  proof_diverges_run_step hE h F

end Machine

end SSA
