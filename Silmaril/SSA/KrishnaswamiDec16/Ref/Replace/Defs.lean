module

public import Silmaril.SSA.Krishnaswami.Ref.Replace.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Effect.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Replace.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- `y # Γ`, in the context `Γ, x, y`. -/
def AssnD16.fresh₂ {A B : S.Ty} : AssnD16 I (B :: A :: Γ) :=
  AssnD16.pure (fun γ => Disjoint (supp (𝔸 := 𝔸) γ.2) (supp γ.1.1)) fun π γ h => by
    show Disjoint (supp (π • γ.2)) (supp (π • γ.1.1))
    rw [supp_smul, supp_smul]
    exact (Finset.disjoint_map _).2 h

/-- `sexact(∃x : A. Q)` and `functional(x : A. Q)`: at each environment at most one heap
satisfies `Q`, with one witness. -/
structure NoChoiceD16 {A B : S.Ty} (Q : AssnD16 I (A :: B :: Γ)) : Prop where
  heap : ∀ (δ : I.env (B :: Γ)) (a a' : I.ty A) (q q' : W),
    q ∈ Q.sat (δ, a) → q' ∈ Q.sat (δ, a') → q = q'
  val : ∀ δ : I.env (B :: Γ), (Q.fam δ).Functional

section Spec

variable {A : S.Ty} {Q : AssnD16 I (A :: .base I.loc :: Γ)}

/-- The outcomes of `new y; inhale (x. Q)` from `v`, in the form that `OutIs.bind` gives. -/
def specOutD16 (Q : AssnD16 I (A :: .base I.loc :: Γ)) (γ : I.env Γ) (v : W) :
    Set (Res 𝔸 (I.ty A × W)) :=
  {o | ∃ (B : Finset 𝔸) (y : 𝔸) (w' : W) (o' : Res 𝔸 (I.ty A × W)),
    I.M.Exits (I.new : I.T 𝔸) v B y w' ∧ Disjoint B (supp γ) ∧
    o' ∈ inhaleSet (Q.fam ((γ, I.ofName y) : I.env (.base I.loc :: Γ))) w' ∧ o = Res.nu B o'}

end Spec

/-- The specification statement `exhale P; new y; inhale (x. Q)`, as a region that jumps to its
one label with the witness. -/
abbrev RTmD16.specTm {A : S.Ty} (P : AssnD16 I Γ) (Q : AssnD16 I (A :: .base I.loc :: Γ)) :
    RTmD16 I Γ (.arr A) .reg :=
  .exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift) (RTmD16.exit (.var .z))))

end Ref

end SSA
