module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms

/-! Silmaril's exit condition for Neel Krishnaswami's `roInv` question. -/

@[expose] public section

namespace SSA.NoStartRO

open _root_.SSA.Ref _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {l : S.LTy}

/-- At an entry satisfying the invariant but admitting no fitting start,
some result accepts the *unchanged* holding. The result may use extra names. -/
def AdmitsReturn (L : LTyR T.parts Γ l) (P J : CAssn T Γ) : Prop :=
  ∀ γ q, q ∈ P.sat γ → q ∈ J.sat γ → ¬ Pool.HasStart I.sig (I.lab l) T.sem ∅ q.1 →
    ∃ x, q ∈ L.at γ x

end SSA.NoStartRO
