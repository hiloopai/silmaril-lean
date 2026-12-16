module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStd.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStd.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)}
  {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

open Ref

/-- **(S14), `spawn`**, in the standard model.  The formula for `emp` has the level `n`. -/
theorem cder_spawnRev (hlaw : CLawRev.SubstClosed (effRev 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlIn (thr 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {φ : Fx}
    {c : CTm (thr 𝔸) Γ (.arr .unit) .reg} {r : CTm (thr 𝔸) Γ l .reg} {εc ε : (effRev 𝔸).E Γ}
    (hP : ∀ γ, Precise (thr 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ∀ p ∈ (thr 𝔸).sem (P.at γ), NoHeld p)
    (hc : CDerRev Sg (effRev 𝔸) Ax (.reg μ (.arr .unit (Ref.obsA (thr 𝔸) (.unit :: Γ) n ∅) φ) c
      ((Ref.obsA (thr 𝔸) Γ n ∅).star P.assn) εc))
    (hr : CDerRev Sg (effRev 𝔸) Ax (.reg μ L r F ε)) :
    CDerRev Sg (effRev 𝔸) Ax (.reg μ L (.spawn P (BodyIn.emp.fml n) c r) (P.assn.star F)
      ((effRev 𝔸).seq (effRev 𝔸).fork ((effRev 𝔸).par εc ((effRev 𝔸).seq (effRev 𝔸).detachAny ε)))) :=
  CDerRev.spawn hlaw μ hP hP' (fun _ => rfl) hc hr

end Std

end SSA
