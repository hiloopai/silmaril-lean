module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Replace.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Effect.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Replace.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l : S.LTy}

/-- `y # Γ`, in the context `Γ, x, y`. -/
def Assn.fresh₂ {A B : S.Ty} : Assn I♭ (B :: A :: Γ) :=
  Assn.pure (fun γ => Disjoint (supp (𝔸 := 𝔸) γ.2) (supp γ.1.1)) fun π γ h => by
    show Disjoint (supp (π • γ.2)) (supp (π • γ.1.1))
    rw [supp_smul, supp_smul]
    exact (Finset.disjoint_map _).2 h

/-- `sexact(∃x : A. Q)` and `functional(x : A. Q)`: at each environment at most one heap
satisfies `Q`, with one witness. -/
structure NoChoice {A B : S.Ty} (Q : Assn I♭ (A :: B :: Γ)) : Prop where
  heap : ∀ (δ : I.env (B :: Γ)) (a a' : I.ty A) (q q' : W),
    q ∈ Q.sat (δ, a) → q' ∈ Q.sat (δ, a') → q = q'
  val : ∀ δ : I.env (B :: Γ), (Q.fam δ).Functional

section Spec

variable {A : S.Ty} {Q : Assn I♭ (A :: .base I.loc :: Γ)}

/-- The outcomes of `new y; inhale (x. Q)` from `v`, in the form that `OutIs.bind` gives. -/
def specOut (Q : Assn I♭ (A :: .base I.loc :: Γ)) (γ : I.env Γ) (v : W) :
    Set (Res 𝔸 (I.ty A × W)) :=
  {o | ∃ (B : Finset 𝔸) (y : 𝔸) (w' : W) (o' : Res 𝔸 (I.ty A × W)),
    I.M.Exits (I.new : I.T 𝔸) v B y w' ∧ Disjoint B (supp γ) ∧
    o' ∈ inhaleSet (Q.fam ((γ, I.ofName y) : I.env (.base I.loc :: Γ))) w' ∧ o = Res.nu B o'}

end Spec

/-- The specification statement `exhale P; new y; inhale (x. Q)`, as a region that jumps to its
one label with the witness. -/
abbrev RTm.specTm {A : S.Ty} (P : Assn I♭ Γ) (Q : Assn I♭ (A :: .base I.loc :: Γ)) :
    RTm I♭ Γ (.arr A) .reg :=
  .exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift) (RTm.exit (.var .z))))

end Ref

end SSA.Designated
