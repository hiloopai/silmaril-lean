module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStd.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStd.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {Sg : Ref.SpecsD16 (modelD16 𝔸)}
  {Ax : Ref.CAxD16 (thrD16 𝔸)}
  {l : sigD16.LTy} {L : Ref.LTyRD16 (thrD16 𝔸).parts Γ l}

open Ref

/-- **(S14), `spawn`**, in the standard model.  The formula for `emp` has the level `n`. -/
theorem cder_spawnD16 (hlaw : CLawD16.SubstClosed (effD16 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlInD16 (thrD16 𝔸) Γ} {F Φ : CAssnD16 (thrD16 𝔸) Γ} {φ : Fx}
    {c : CTmD16 (thrD16 𝔸) Γ (.arr .unit) .reg} {r : CTmD16 (thrD16 𝔸) Γ l .reg} {εc ε : (effD16 𝔸).E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise (thrD16 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty →
      ∀ p ∈ (thrD16 𝔸).sem (P.at γ), NoHeld p)
    (hc : CDerD16 Sg (effD16 𝔸) Ax (.reg μ (.arr .unit (Ref.obsAD16 (thrD16 𝔸) (.unit :: Γ) n ∅) φ) c
      (((Ref.obsAD16 (thrD16 𝔸) Γ n ∅).star P.assn).and Φ) εc))
    (hr : CDerD16 Sg (effD16 𝔸) Ax (.reg μ L r F ε)) :
    CDerD16 Sg (effD16 𝔸) Ax (.reg μ L (.spawn P (BodyInD16.emp.fml n) c r) (P.assn.star F)
      ((effD16 𝔸).seq (effD16 𝔸).fork ((effD16 𝔸).par εc ((effD16 𝔸).seq (effD16 𝔸).detachAny ε)))) :=
  CDerD16.spawn hlaw μ hΦ hent hP hP' (fun _ => rfl) hc hr

end Std

end SSA
