module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.EffGens.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffGens.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

/-- The generators of the model have the predicates on segments that the algebra gives them. -/
structure Graded.EffGens (Es : EffSemD16 I) (Sg : SpecsD16 I) (𝓔 : Graded.CEffAlg T) : Prop where
  /-- an action, at a state of its precondition -/
  act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (π : Pred),
    𝓔.pred π (𝓔.act f v) → ∀ (a : I.ty (S.esrc f)) (b : I.ty (Sg.sp f).G),
    ∀ h ∈ (Sg.sp f).pre a b, ∀ D : Finset 𝔸, Supports (↑D : Set 𝔸) (I.act f a) → supp h ⊆ D →
      Es.Ψ π (I.ty (S.etrg f)) D (I.act f a) h
  /-- `observe` of a functional family, at a part of it -/
  observe : ∀ {Γ : Ctx S} (π : Pred), 𝓔.pred π (𝓔.observe (Γ := Γ)) → ∀ {A : S.Ty}
    (𝓟 : Fam 𝔸 (I.ty A) W), 𝓟.Functional → ∀ (a : I.ty A), ∀ h ∈ 𝓟.sat a, ∀ D : Finset 𝔸,
      Supports (↑D : Set 𝔸) (I.observe A 𝓟) → supp h ⊆ D → Es.Ψ π (I.ty A) D (I.observe A 𝓟) h

end Ref

end SSA
