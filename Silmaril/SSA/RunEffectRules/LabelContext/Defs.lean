module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Defs

/-! Labels as holes in Neel Krishnaswami's grammar of programs.
The incoming label value and the environment may both carry names. -/

@[expose] public section

namespace SSA.RunEffects.Judgment.Label

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- Adapt the region hole by also passing the input of a label.
The signature has one kind of hole, which may occur many times. -/
def holes (I : Model A 𝒟 W) (Γ : Ctx S) (k l : S.LTy) : ActSig where
  Kind := PUnit
  Arg := fun _ => (I.env Γ × I.lab k) × Obs
  Ret := fun _ => I.lab l

instance (i : (holes I Γ k l).Kind) : Nominal A ((holes I Γ k l).Arg i) :=
  inferInstanceAs (Nominal A ((I.env Γ × I.lab k) × Obs))

instance (i : (holes I Γ k l).Kind) : Nominal A ((holes I Γ k l).Ret i) :=
  inferInstanceAs (Nominal A (I.lab l))

/-- The incoming value selects the admitted parts. The token is
threaded through the ordinary output post. -/
def ty (L : LTyR T.parts Γ l) (N : LTyR T.parts Γ k) : Pool.HoleTy A W T.Fml (holes I Γ k l) where
  pre := fun _ a => {p | (p, a.2) ∈ N.at a.1.1 a.1.2}
  post := fun _ a _ => postD L a.1.1 a.2

noncomputable def fill (t : CTm T Γ ξ l (.lab k)) : Pool.Fill A I.sig T.Fml (holes I Γ k l) :=
  fun _ a => t.den a.1.1 a.1.2

theorem supports (t : CTm T Γ ξ l (.lab k)) : Pool.Fill.Supports (∅ : Finset A) (fill t) :=
  fun _ σ _ a => t.den_smul σ a.1.1 a.1.2

end SSA.RunEffects.Judgment.Label
