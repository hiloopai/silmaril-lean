module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvance.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolFreshSim.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolResume.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdvanceRun.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A run after the step of a local thread (theorems.md (A6), for a pool)

A thread `s` of a pool is at an action that does not consult the frame, which always has an outcome.
What a run of the pool shows, a run shows in which `s` takes its step first, up to a renaming
that fixes the names known.  The run has a first step of `s`, or none
(`Run/SysFirst.lean`).  If it has one, the step is taken with the same outcome at the front, and the
steps and moves before it are the same beside the part after (`Thread/PoolAdvance.lean`).  If it
has none, `s` takes its step with some outcome at the front, the run is renamed so that it has no
name that the step makes (`Thread/PoolFreshSim.lean`), and the steps and moves are the same.

* `SStep M sem E s`: a step of the thread `s` at an action of the model.
* `advance_fin`, `advance_inf`: what a finite run shows, and an infinite run, after a step of `s`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- A step of the thread `s` at an action of the model, beside `E`. -/
inductive SStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (s : 𝔸) : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} {k : S.Kind}
      {v : S.Arg k} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
      {p e : Part 𝔸 W Fml} {B : Finset 𝔸} {b : S.Ret k} {w' h' : W} :
      FitsAt sem σ (E.part q) z → σ.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p) →
      BigJoin (σ.part (E.part q)) (σ.slots.erase (.thr s)) e → Join p e z →
      M.ActStep ⟨k, v⟩ z.1 B b w' → Join h' e.1 w' → Disjoint B (D ∪ supp z.1) →
      SStep M sem E s (D, σ, q)
        (D ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1, σ.setThr s (κ b) (h', p.2), q)

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- It is a step of the pool. -/
theorem SStep.step {s : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : SStep M sem E s u u') : (sys M sem E).step u u' := by
  cases h with
  | mk hF ht he hpe hact hj' hd => exact EStep.mk hF (Step.base ht he hpe hact hj') hd

variable [MulAction (FinPerm 𝔸) E.Q]

/-! ## The pool of the thread, beside the others -/

/-! ## The run in which the thread takes no step -/

/-- A state of a run in which the thread `s` takes no step, and the state renamed, so that it has no
name of `B₀`, in which `s` has taken its step. -/
def AdvF (M : Machine 𝔸 S W) (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (sem : Fml → Set (Part 𝔸 W Fml)) (D B₀ : Finset 𝔸) (s : 𝔸) (k₀ : S.Kind) (v₀ : S.Arg k₀)
    (b₀ : S.Ret k₀) (h' : W) (c' : Tree (thrSigF 𝔸 Fml S).R X) (σ₂ : Cfg 𝔸 S W Fml X)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)) : Prop :=
  u.2.2.1 = σ₂ ∧ ∃ x, FreshRel (E.idle S sem) D B₀ u x ∧ GoodRev M sem x.1 x.2.1 x.2.2.2.1 ∧
    AdvR M E s k₀ v₀ B₀ b₀ h' c' x v

end Pool

end SSA
