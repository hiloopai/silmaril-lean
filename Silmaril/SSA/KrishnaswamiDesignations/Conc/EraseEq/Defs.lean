module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Erase.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Local.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 𝒟 W}

open Ref

/-- The embedding of a term of λ_lab at a marking, along a renaming of its variables to the
computational variables of the marking. -/
noncomputable def LTm.embTo (T : ThrModel I.toInterpretation 𝒩) : {Δ : Ctx S} → {L : S.LTy} → {P : S.CTy} →
    LTm S Δ L P →
    {Γ : Ctx S} → (ξ : Comp Γ) → Ren Δ ξ.ctx → CTm T Γ ξ L P
  | _, _, _, .stoup, _, _, _ => .stoup
  | _, _, _, .fst t, _, ξ, ρ => .fst (LTm.embTo T t ξ ρ)
  | _, _, _, .snd t, _, ξ, ρ => .snd (LTm.embTo T t ξ ρ)
  | _, _, _, .pair t s, _, ξ, ρ => .pair (LTm.embTo T t ξ ρ) (LTm.embTo T s ξ ρ)
  | _, _, _, .top, _, _, _ => .top
  | _, _, _, .lam r, _, ξ, ρ => .lam (LTm.embTo T r ξ.c ρ.lift)
  | _, _, _, .fix s t, _, ξ, ρ => .fix (LTm.embTo T s ξ ρ) (LTm.embTo T t ξ ρ)
  | _, _, _, .app t v, _, ξ, ρ => .app (LTm.embTo T t ξ ρ) (v.ren ρ)
  | _, _, _, .let_ v r, _, ξ, ρ => .let_ (v.ren ρ) (LTm.embTo T r ξ.c ρ.lift)
  | _, _, _, .op f v r, _, ξ, ρ => .op f (v.ren ρ) (LTm.embTo T r ξ.c ρ.lift)
  | _, _, _, .letpair v r, _, ξ, ρ => .letpair (v.ren ρ) (LTm.embTo T r ξ.c.c ρ.lift.lift)
  | _, _, _, .case v r₁ r₂, _, ξ, ρ =>
    .case (v.ren ρ) (LTm.embTo T r₁ ξ.c ρ.lift) (LTm.embTo T r₂ ξ.c ρ.lift)
  | _, _, _, .abort v, _, _, ρ => .abort (v.ren ρ)
  | _, _, _, .slet t u, _, ξ, ρ => .slet (LTm.embTo T t ξ ρ) (LTm.embTo T u ξ ρ)

/-- **A term of λ_lab over the computational variables of a marking, as a term of the calculus**
at that marking. -/
noncomputable abbrev LTm.embAt (T : ThrModel I.toInterpretation 𝒩) {Γ : Ctx S} (ξ : Comp Γ) {L : S.LTy}
    {P : S.CTy}
    (u : LTm S ξ.ctx L P) : CTm T Γ ξ L P :=
  LTm.embTo T u ξ (Ren.id ξ.ctx)

namespace Ref

variable {T : ThrModel I.toInterpretation 𝒩}

/-- The relation of the law `observe-discard`: `let ‖y‖ = observe(y. P); r ↦ r`, for `r` without
the ghost variable `y`. -/
inductive CTm.ObsDiscard : CTmRel T
  | mk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (A : S.Ty) (Q : Assn I.toInterpretation (A :: Γ))
      (r : CTm T Γ ξ l .reg) : ObsDiscard Γ ξ l .reg (.observe A Q r.wkG) r

/-- An action of the signature of the model, among the actions of the trees of threads: not a
ghost step and not a step of threads. -/
def ThrModel.RealNode (T : ThrModel I.toInterpretation 𝒩) (a : (thrSigF 𝔸 T.Fml I.sig).Act) :
    Prop :=
  ∃ (f : S.EOp) (v : I.ty (S.esrc f)), a = ⟨.inl (.inl f), v⟩

/-- Every action of the denotation is an action of the signature of the model. -/
@[reducible]
def CSemReal (T : ThrModel I.toInterpretation 𝒩) (l : S.LTy) : (P : S.CTy) → CSem T l P → Prop
  | .lab _, f => ∀ e, Machine.Acts T.RealNode (f e)
  | .reg, c => Machine.Acts T.RealNode c

end Ref

end SSA.Designated
