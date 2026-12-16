module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyRel.Defs
public import Silmaril.SSA.MixedSafety.Family.Defs
public import Silmaril.SSA.MixedSafety.Reply.Defs

/-! A holding for Krishnaswami's partial-mode interface. Logical erasure
and the state available to machine observations can differ. -/

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Ref
open scoped ProdAlg

variable {𝔸 W M : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 M]
  {S : Sig} {I : ModelD16 𝔸 S W} (T : ThrModelD16 I)

/-- Lift the partial return post and retain the obligation token. No
stop of the principal thread is allowed. -/
noncomputable def partRel (N : Machine 𝔸 (I.sig.withView 𝔸) M)
    (sem : RSem 𝔸 M T.Fml) (E : XFam 𝔸 I.sig M T.Fml)
    (erase : M → W) (cur : RA.View 𝔸 → M → Prop) : SafeRel T where
  Rs := RA.View 𝔸 × LPart 𝔸 M T.Fml
  er ρ := ((erase ρ.2.1.1, ρ.2.1.2), ρ.2.2)
  Kn D ρ := cur ρ.1 ρ.2.1.1 ∧ supp (𝔸 := 𝔸) ρ.1 ⊆ D ∧ supp (𝔸 := 𝔸) ρ.2.1 ⊆ D
  safe Post D c ρ :=
    RSafeX N sem E (fun _ => {y |
      (y.1, (erase y.2.2.1, y.2.2.2)) ∈ postP Post ρ.2.2 ∧ cur y.2.1 y.2.2.1})
      (fun _ => ∅) D ρ.1 c ρ.2.1

variable {T}

/-- The released `SafeRel.Observe` clause with one additional premise
on the family at the actual environment. -/
def ObserveWhen (R : SafeRel T) (ok : ∀ A, Fam 𝔸 (I.ty A) W → Prop) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {A : S.Ty}
    {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ} (e : Tm S .pure Γ A) {γ : I.env Γ}
    {d : I.ty A → T.Tr (I.lab l)},
    ((((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → ok A (P.fam γ)) →
    ((((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d →
    (∀ x, R.ValidAt Post (supp ((γ, x) : I.env (A :: Γ))) (d x)
      ((((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e)).sat (γ, x))) →
    R.ValidAt Post (supp γ)
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) d)
      (((liftAD16 T (P.subst e)).star F).sat γ)

end Silmaril.SSA.MixedSafety
