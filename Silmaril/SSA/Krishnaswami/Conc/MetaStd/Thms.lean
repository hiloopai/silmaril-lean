module

public import Silmaril.SSA.Krishnaswami.Conc.MetaDerived.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The derived formers in the standard model (notes/concurrent/syntax.md 3.12)

The effect algebra of the standard model, `Std.eff`, has the laws (F1) to (F8) as every `CEffAlg`,
so the syntactic properties of `Conc/Meta*.lean` hold of it as they are.  What the standard model
adds is a formula for `emp`, which `spawn` asks.

* `Std.cder_spawn`: (S14), the rule `spawn` at the formula `emp` of the standard model.
-/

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
theorem cder_spawn (hlaw : CLaw.SubstClosed (eff 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlIn (thr 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {φ : Fx}
    {c : CTm (thr 𝔸) Γ (.arr .unit) .reg} {r : CTm (thr 𝔸) Γ l .reg} {εc ε : (eff 𝔸).E Γ}
    (hP : ∀ γ, Precise (thr 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ∀ p ∈ (thr 𝔸).sem (P.at γ), NoHeld p)
    (hc : CDer Sg (eff 𝔸) Ax (.reg μ (.arr .unit (Ref.obsA (thr 𝔸) (.unit :: Γ) n ∅) φ) c
      ((Ref.obsA (thr 𝔸) Γ n ∅).star P.assn) εc))
    (hr : CDer Sg (eff 𝔸) Ax (.reg μ L r F ε)) :
    CDer Sg (eff 𝔸) Ax (.reg μ L (.spawn P (BodyIn.emp.fml n) c r) (P.assn.star F)
      ((eff 𝔸).seq (eff 𝔸).fork ((eff 𝔸).par εc ((eff 𝔸).seq (eff 𝔸).detachAny ε)))) :=
  CDer.spawn hlaw μ hP hP' (fun _ => rfl) hc hr

end Std

end SSA
