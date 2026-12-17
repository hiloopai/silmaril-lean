module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRBind.lean
   Revisions d3fc7e26a9140566dfc09284fab29b798806d60e
   and 34af351999ebc09302b5b98103b3078a7c7ba77e.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Nonblocking lock operations, principal stop and iteration on valid runs. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

section ThrOp

/-- Every live thread is either the given primitive or a return. -/
def AllOp (a : (thrSigF 𝔸 Fml S).Act) (σ : Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R a)) : Prop :=
  ∀ s c p, σ.pool.val s = some (c, p) → c = Tree.op a ∨ ∃ x, c = Tree.ret x

end ThrOp

section AcquireFull

variable {ℓ : 𝔸} {E : Env 𝔸 W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩)}

/-- Keep the owned part fixed while the primitive is still pending. -/
def AllOpAt (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml)
    (σ : Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R a)) : Prop :=
  ∀ s c p', σ.pool.val s = some (c, p') → (c = Tree.op a ∧ p' = p) ∨ ∃ x, c = Tree.ret x

end AcquireFull

end Pool

end SSA
