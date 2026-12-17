module

public import Silmaril.SSA.LoopObservation.Projection.Defs
import Silmaril.Proofs.SSA.LoopObservation.Projection
import Silmaril.Proofs.SSA.LoopObservation.Simulation

/-! # Loop simulation with the typing convention of equations §4.1

Independent proofs for Neel Krishnaswami’s *ssa-v2*, ghost operations,
case (b). See `docs/ssa/ssa-v2/comparisons/loop-retraction.md`. -/

public section

namespace SSA.LoopRetraction

open Designated Designated.Ref SepAlg
open scoped ProdAlg
open SSA.Ref (CRuleD16)
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m n : S.LTy}
  {E : CEffAlg T} {Ax : CAx T} {Sg : Specified.Ref.OpSpecs T}
  {R : Bool → CRuleD16 → Prop} {b : Bool}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ n}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k n) (.lab n)}
  {h : CTm T Γ ξ n (.lab m)} {π : CTm T Γ ξ m (.lab n)}

/-- An ordinary partial typing suffices for the implicit premise. -/
theorem Endpoint.of_lab {D : CJudg T E → Prop} (d : D (.lab .part L s K)) : Endpoint D L s K :=
  ⟨_, _, rfl, rfl, d⟩

/-- Retype a pure label, even in total mode, preserving the entire exit,
entry assertion and term. No closure hypothesis on the axioms. The
result uses only rules shared by both calculi and no read-only invariant. -/
theorem projection {μ ν : Mode} (p : s.Pure) (d : Lockset.Ref.CDer Sg E Ax (.lab μ L s K)) :
    RunOrder.Ref.CDerOn Sg E Ax PureRules (.lab ν L s (K.set Fx.none)) :=
  Proofs.projection p d

/-- A common choice of effects for composing independently typed labels. -/
theorem Endpoint.erase (H : Lockset.Ref.StoupRules Sg E Ax R)
    (d : Endpoint (Lockset.Ref.CDerOn Sg E Ax R) L s K) :
    Lockset.Ref.CDerOn Sg E Ax R (.lab .part (L.set Fx.none) s (K.set Fx.none)) :=
  Proofs.erase H d

theorem Endpoint.eraseRun (H : RunOrder.Ref.StoupRules Sg E Ax R)
    (d : Endpoint (RunOrder.Ref.CDerOn Sg E Ax R) L s K) :
    RunOrder.Ref.CDerOn Sg E Ax R (.lab .part (L.set Fx.none) s (K.set Fx.none)) :=
  Proofs.eraseRun H d

/-- Historical laws. The substituted right endpoint is exactly what
remains to be typed. No intermediate typing or restriction on the use
of read-only invariance, effect transfer, actions or thread formers. -/
theorem simulation_iff (H : Lockset.Ref.StoupRules Sg E Ax R) (D : Steps R b)
    (inc : ∀ b c, PureRules b c → R b c) (eff : R b .effLab)
    (allow : R b .fixUnif ∨ R b .fixUnifN ∧ π.KeepsNames M')
    (d : MapBack (Lockset.Ref.CDerOn Sg E Ax R) b L K M M' s t u h π) :
    TypedEq (Lockset.Ref.CDerOn Sg E Ax R) b L (.fix s t) (h.ssubst (.fix s u)) M ↔
      Endpoint (Lockset.Ref.CDerOn Sg E Ax R) L (h.ssubst (.fix s u)) M :=
  ⟨TypedEq.right, Proofs.simulate H D inc eff allow d⟩

/-- Revised law table. Cancellation is derived within that table at
either flag. The projection is typed without any equation laws. -/
theorem simulationRun_iff (H : RunOrder.Ref.StoupRules Sg E Ax R) (D : Steps R b)
    (inc : ∀ b c, PureRules b c → R b c) (eff : R b .effLab)
    (allow : R b .fixUnif ∨ R b .fixUnifN ∧ π.KeepsNames M')
    (d : MapBack (RunOrder.Ref.CDerOn Sg E Ax R) b L K M M' s t u h π) :
    TypedEq (RunOrder.Ref.CDerOn Sg E Ax R) b L (.fix s t) (h.ssubst (.fix s u)) M ↔
      Endpoint (RunOrder.Ref.CDerOn Sg E Ax R) L (h.ssubst (.fix s u)) M :=
  ⟨TypedEq.right, Proofs.simulateRun H D inc eff allow d⟩

end SSA.LoopRetraction
