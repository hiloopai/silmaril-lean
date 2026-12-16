module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaDerived.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStd.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Ref.SpecsD16 (modelD16 𝔸)}
  {Ax : Ref.CAx9BA (thrD16 𝔸)}
  {l : sigD16.LTy} {L : Ref.LTyRD16 (thrD16 𝔸).parts Γ l}

open Ref

/-- **(S14), `spawn`**, in the standard model.  The formula for `emp` has the level `n`. -/
theorem cder_spawn9BA (hlaw : CLaw9BA.SubstClosed (eff9BA 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlInD16 (thrD16 𝔸) Γ} {F Φ : CAssnD16 (thrD16 𝔸) Γ} {φ : Fx}
    {c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg} {r : CTm9BA (thrD16 𝔸) Γ ξ l .reg} {εc ε : (eff9BA 𝔸).E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise (thrD16 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty →
      ∀ p ∈ (thrD16 𝔸).sem (P.at γ), NoHeld p)
    (hc : CDer9BA Sg (eff9BA 𝔸) Ax (.reg μ (.arr .unit (Ref.obsAD16 (thrD16 𝔸) (.unit :: Γ) n ∅) φ) c
      (((Ref.obsAD16 (thrD16 𝔸) Γ n ∅).star P.assn).and Φ) εc))
    (hr : CDer9BA Sg (eff9BA 𝔸) Ax (.reg μ L r F ε)) :
    CDer9BA Sg (eff9BA 𝔸) Ax (.reg μ L (.spawn P (BodyInD16.emp.fml n) c r) (P.assn.star F)
      ((eff9BA 𝔸).seq (eff9BA 𝔸).fork ((eff9BA 𝔸).par εc ((eff9BA 𝔸).seq (eff9BA 𝔸).detachAny ε)))) :=
  CDer9BA.spawn hlaw μ hΦ hent hP hP' (fun _ => rfl) hc hr

end Std

end SSA
