module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolAdvance.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolFreshSim.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdvanceRun.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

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

variable {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

/-! ## The pool of the thread, beside the others -/

/-! ## The run in which the thread takes no step -/

/-- A state of a run in which the thread `s` takes no step, and the state renamed, so that it has no
name of `B₀`, in which `s` has taken its step.  The state renamed has the invariant: none of its
runs comes to a fault. -/
def AdvFSound (M : Machine 𝔸 S W) (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (sem : Fml → Set (Part 𝔸 W Fml)) (D B₀ : Finset 𝔸) (s : 𝔸) (k₀ : S.Kind) (v₀ : S.Arg k₀)
    (b₀ : S.Ret k₀) (h' : W) (c' : Tree (thrSigF 𝔸 Fml S).R X) (σ₂ : Cfg 𝔸 S W Fml X)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)) : Prop :=
  u.2.2.1 = σ₂ ∧ ∃ x, FreshRel (E.idle S sem) D B₀ u x ∧ Sound M sem (E.idle S sem) x ∧
    AdvR M E s k₀ v₀ B₀ b₀ h' c' x v

end Pool

end SSA
