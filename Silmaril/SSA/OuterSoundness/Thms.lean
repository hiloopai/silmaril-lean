module

public import Silmaril.SSA.OuterSoundness.Sound
public import Silmaril.SSA.OuterSoundness.Transfer
public import Silmaril.SSA.OuterSoundness.Boundary

/-! # T2 and T4 for Neel Krishnaswami's concurrent equations
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-outer-soundness.md`.
-/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l} {μ : Mode} {b : Bool}

/-- Semantic eq-effect for sequential regions, including outer equations.
Safety in the requested mode comes from the left typing. -/
theorem effect_region {a a' : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε₀ ε : (eff 𝔸).E Γ}
    (ha : DeterministicRule.Sequential a) (ha' : DeterministicRule.Sequential a')
    (empty : ∀ γ, AdmitsEmptyTokens (thr 𝔸) (P.sat γ))
    (left : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L a P ε₀))
    (eq : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L a a' P))
    (right : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L a' P ε)) :
    (CJudg.reg (𝓔 := eff 𝔸) μ L a P ε).Valid (effSem 𝔸) :=
  ⟨by cases μ <;> exact (standard left).1, (region_effects equivariant noInvent Heap.w1 localAct
    (locksPrecise_of_precise thr_precise) ha ha' empty (standard eq) _).mpr (standard right).2⟩

/-- Semantic eq-effect for sequential labels. Only entry effects may change. -/
theorem effect_label {a a' : CTm (thr 𝔸) Γ l (.lab k)} {M₀ M : LTyR (thr 𝔸).parts Γ k}
    (ha : SequentialLabel a) (ha' : SequentialLabel a')
    (empty : ∀ γ e, AdmitsEmptyTokens (thr 𝔸) (M.at γ e))
    (left : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab μ L a M₀)) (same : M₀.set Fx.none = M.set Fx.none)
    (eq : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqLab b L a a' M))
    (right : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L a' M)) :
    (CJudg.lab (𝓔 := eff 𝔸) μ L a M).Valid (effSem 𝔸) := by
  refine ⟨?_, (label_effects equivariant noInvent Heap.w1 localAct
    (locksPrecise_of_precise thr_precise) ha ha' empty (standard eq)).mpr (standard right).2⟩
  cases μ <;> exact (standard left).1.sub fun γ e => (LTyR.at_eq_of_set_eq same γ e).superset

end SSA.OuterSoundness
