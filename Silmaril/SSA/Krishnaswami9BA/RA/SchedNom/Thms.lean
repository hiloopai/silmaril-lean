module

public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.SchedNom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

/-- A run of the RA pool that exits has a number of steps. -/
theorem RPoolExitsV.exitsN {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (h : RPoolExitsV MR c m B x V m') : ∃ n, RPoolExitsN9BA MR n c m B x V m' :=
  RPoolExitsV.proof_exitsN h

/-- The runs of the RA pool that exit in `n` steps are equivariant. -/
theorem RPoolExitsN9BA.smul (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} {x : X} {V : RA.View 𝔸} (h : RPoolExitsN9BA MR n c m B x V m')
    (π : FinPerm 𝔸) :
    RPoolExitsN9BA MR n (π • c) (π • m) (B.map π.toEmbedding) (π • x) (π • V) (π • m') :=
  RPoolExitsN9BA.proof_smul hE h π

/-! ## Runs that exit, as chains -/

open Machine in
/-- A run of the RA pool that exits has the outcome of a run of the RA pool that is a run of `T`,
if each step of the RA pool whose names avoid what `T` knows is a step of `T`.  As
`Machine.PoolExits.chain` for the SC pool. -/
theorem RPoolExitsV.chain (hE : MR.Equivariant) {α : Type*}
    (Rl : St 𝔸 S X × Views 𝔸 → Mem → α → Prop) (F : α → Finset 𝔸)
    (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (c : St 𝔸 S X × Views 𝔸) (m : Mem) (a : α) (B : Finset 𝔸)
      (c' : St 𝔸 S X × Views 𝔸) (m' : Mem),
      Rl c m a → RPoolStep MR c m B c' m' → Disjoint B (F a) → ∃ a', T a B a' ∧ Rl c' m' a')
    {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X} {V : RA.View 𝔸} {a : α}
    (h : RPoolExitsV MR c m B x V m') (hR : Rl c m a) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (m₁ : Mem) (c₁ : St 𝔸 S X × Views 𝔸) (a₁ : α),
      Chain T a B₁ a₁ ∧ Rl c₁ m₁ a₁ ∧ c₁.1.Done x₁ ∧
        Res.mk B (x, V, m') = Res.mk B₁ (x₁, c₁.2.view Thr.main, m₁) :=
  RPoolExitsV.proof_chain hE Rl F T hstep h hR

/-! ## Runs that diverge -/

/-- The runs of the RA pool that diverge are equivariant. -/
theorem RPoolDiverges.smul (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDiverges MR c m) (π : FinPerm 𝔸) : RPoolDiverges MR (π • c) (π • m) :=
  RPoolDiverges.proof_smul hE h π

/-- A run of the RA pool that diverges: a thread is at `⊥`, or the pool takes a step whose names
avoid `F`, to a configuration from which a run diverges. -/
theorem RPoolDiverges.step_avoid (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDiverges MR c m) (F : Finset 𝔸) :
    (∃ i, c.1.tree i = some ⊥) ∨
      ∃ B c' m', RPoolStep MR c m B c' m' ∧ Disjoint B F ∧ RPoolDiverges MR c' m' :=
  RPoolDiverges.proof_step_avoid hE h F

/-! ## Runs that end in a deadlock -/

/-- The stuck configurations of the RA pool are equivariant. -/
theorem RPoolStuck9BA.smul (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolStuck9BA MR c m) (π : FinPerm 𝔸) : RPoolStuck9BA MR (π • c) (π • m) :=
  RPoolStuck9BA.proof_smul hE h π

/-- A run of the RA pool that ends in a deadlock has a number of steps. -/
theorem RPoolDeadlocks9BA.deadlocksIn {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDeadlocks9BA MR c m) : ∃ n, RPoolDeadlocksIn MR n c m :=
  RPoolDeadlocks9BA.proof_deadlocksIn h

theorem RPoolDeadlocksIn.smul (hE : MR.Equivariant) (π : FinPerm 𝔸) :
    ∀ (n : ℕ) {c : St 𝔸 S X × Views 𝔸} {m : Mem}, RPoolDeadlocksIn MR n c m →
      RPoolDeadlocksIn MR n (π • c) (π • m) :=
  RPoolDeadlocksIn.proof_smul hE π

/-- The first step of a run of the RA pool that ends in a deadlock may avoid any finite set of
names. -/
theorem RPoolDeadlocksIn.avoid (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDeadlocksIn MR (n + 1) c m) (F : Finset 𝔸) :
    ∃ B c' m', RPoolStep MR c m B c' m' ∧ Disjoint B F ∧ RPoolDeadlocksIn MR n c' m' :=
  RPoolDeadlocksIn.proof_avoid hE h F

end RAV

end SSA
