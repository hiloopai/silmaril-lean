module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

/-! ## The steps -/

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

/-- A run of the RA pool from `(c, m)` exits at `x` in `m'`, with the view `V` of the main thread
at the exit. -/
inductive RPoolExitsV : St 𝔸 S X × Views 𝔸 → Mem → Finset 𝔸 → X → RA.View 𝔸 → Mem → Prop
  | done {c : St 𝔸 S X × Views 𝔸} {m : Mem} {x : X} :
      c.1.Done x → RPoolExitsV c m ∅ x (c.2.view Thr.main) m
  | step {c c' : St 𝔸 S X × Views 𝔸} {m m' m'' : Mem} {B B' : Finset 𝔸} {x : X}
      {V : RA.View 𝔸} :
      RPoolStep MR c m B c' m' → RPoolExitsV c' m' B' x V m'' →
      RPoolExitsV c m (B ∪ B') x V m''

/-- The configuration `(c, m)` of the RA pool is stuck: it is not done and no thread is enabled, or
an enabled thread is at an action of the model that has no outcome in `m` at the view of the
thread. -/
def RPoolStuck9BA (c : St 𝔸 S X × Views 𝔸) (m : Mem) : Prop :=
  ((¬ ∃ x, c.1.Done x) ∧ ∀ i, ¬ c.1.Enabled i) ∨
    ∃ (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
      (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
      c.1.tree i = some (Tree.node ⟨.inl k, v⟩ κ) ∧
        MR.step (⟨k, (v, c.2.view i)⟩ : (S.withView 𝔸).Act) m = some ∅

/-- Some run of the RA pool from `(c, m)` ends in a deadlock. -/
def RPoolDeadlocks9BA (c : St 𝔸 S X × Views 𝔸) (m : Mem) : Prop :=
  ∃ c' m', RPoolReaches MR c m c' m' ∧ RPoolStuck9BA MR c' m'

variable {MR}

/-- A run that exits with a view of the main thread is a run that exits. -/
theorem RPoolExitsV.exits {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (h : RPoolExitsV MR c m B x V m') : RPoolExits MR c m B x m' := by
  induction h with
  | done hx => exact .done hx
  | step hs _ ih => exact .step hs ih

end RAV

end SSA
