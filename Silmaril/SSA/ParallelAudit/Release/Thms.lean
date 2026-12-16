module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.ContextsComparison.Feedback.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Release.Exhale
import Silmaril.Proofs.SSA.ParallelAudit.Release.Feedback

/-! # What a closed program sees of a release before divergence

New Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/lab-assertions-threads.md` §10.5. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace SSA.Pool.Fill

open Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} [Nonempty T.Fml] {H : ActSig.{0}}
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {ty : HoleTy 𝔸 W T.Fml H} {s : Finset 𝔸} {l r : Fill 𝔸 I.sig T.Fml H}

/-- Under the hypotheses of region adequacy, a valid filling that exhales and
diverges is contextually equal to immediate divergence. The family may vary
with the hole and its argument. This uses the pinned non-stopping programs
with holes and compares their scheduler outcomes including divergence. -/
theorem ctxEq_exhale_bot (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hr : Fill.Has I.Mt T.sem ty s r) (hl : ∀ k γ, l k γ = ⊥)
    (A : S.Ty) (F : (k : H.Kind) → H.Arg k → Fam 𝔸 (I.ty A) W)
    (he : ∀ k γ, r k γ = Tree.thrF ((I.exhale A (F k γ)).bind fun _ => ⊥)) :
    Fill.CtxEq I.Mt T.sem ty s l r :=
  ReleaseProofs.ctxEq_exhale_bot A hE hI hW hL hr hl F he

end SSA.Pool.Fill

namespace SSA.ContextsComparison.Feedback

open Ref SSA.Std

/-- The typed fix-sim example applied to unit. Every safe enclosing program
has the same closed outcomes with or without giving up the owned zero cell. -/
theorem simulation_ctxEq :
    Pool.Fill.CtxEq (model ℕ).Mt (thr ℕ).sem (regTy empty (liftA (thr ℕ) Q)) ∅
      (regFill (CTm.app loop .unit)) (regFill (CTm.app (give.ssubst loop) .unit)) :=
  Pool.ReleaseProofs.simulation_ctxEq

/-- Open pool equivalence fails for the very same fillings at that contract.
The proof reuses the finite-coverage separation in `simulation_fails`. -/
theorem simulation_not_equiv :
    ¬ Pool.Fill.Equiv (model ℕ).Mt (thr ℕ).sem (regTy empty (liftA (thr ℕ) Q)) ∅
      (regFill (CTm.app loop .unit)) (regFill (CTm.app (give.ssubst loop) .unit)) :=
  Pool.ReleaseProofs.simulation_not_equiv

end SSA.ContextsComparison.Feedback
