module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaDerived.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-- `spawn[P, E] (k'. c); r`, for a formula `E` for `emp`: the child is detached at once. -/
def CTmD16.spawn (P E : FmlInD16 T Γ) (c : CTmD16 T Γ (.arr .unit) .reg) (r : CTmD16 T Γ l .reg) :
    CTmD16 T Γ l .reg :=
  .fork P E c (.detach (.var .z) r.wk)

/-- `par[P₁, Q₁] (k₁. r₁) (k₂. r₂); r`: the second thread runs in the parent, and joins the first
at its exit. -/
def CTmD16.par (P₁ Q₁ : FmlInD16 T Γ) (r₁ r₂ : CTmD16 T Γ (.arr .unit) .reg) (r : CTmD16 T Γ l .reg) :
    CTmD16 T Γ l .reg :=
  .fork P₁ Q₁ r₁ (.slet (.lam (CTmD16.join (.var .z) r.wk).wk) r₂.wk)

/-- The body of the exit of the second thread of `par` is `join a; r`, weakened twice. -/
theorem CTmD16.par_eq (P₁ Q₁ : FmlInD16 T Γ) (r₁ r₂ : CTmD16 T Γ (.arr .unit) .reg) (r : CTmD16 T Γ l .reg) :
    CTmD16.par P₁ Q₁ r₁ r₂ r =
      .fork P₁ Q₁ r₁ (.slet (.lam (.join (.var (.s .z)) r.wk.wk)) r₂.wk) := rfl

end Ref

end SSA
