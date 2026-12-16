module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaStd.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/MetaStd.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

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
theorem Graded.cder_spawn (hlaw : Graded.CLaw.SubstClosed (Graded.eff 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlInD16 (thrD16 𝔸) Γ} {F Φ : CAssnD16 (thrD16 𝔸) Γ} {φ : Fx}
    {c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg} {r : CTm9BA (thrD16 𝔸) Γ ξ l .reg} {εc ε : (Graded.eff 𝔸).E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise (thrD16 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty →
      ∀ p ∈ (thrD16 𝔸).sem (P.at γ), NoHeld p)
    (hc : Graded.CDer Sg (Graded.eff 𝔸) Ax (.reg μ (.arr .unit (Ref.obsAD16 (thrD16 𝔸) (.unit :: Γ) n ∅) φ) c
      (((Ref.obsAD16 (thrD16 𝔸) Γ n ∅).star P.assn).and Φ) εc))
    (hr : Graded.CDer Sg (Graded.eff 𝔸) Ax (.reg μ L r F ε)) :
    Graded.CDer Sg (Graded.eff 𝔸) Ax (.reg μ L (.spawn P (BodyInD16.emp.fml n) c r) (P.assn.star F)
      ((Graded.eff 𝔸).seq (Graded.eff 𝔸).fork ((Graded.eff 𝔸).par εc ((Graded.eff 𝔸).seq (Graded.eff 𝔸).detachAny ε)))) :=
  Graded.CDer.spawn hlaw μ hΦ hent hP hP' (fun _ => rfl) hc hr

end Std

end SSA
