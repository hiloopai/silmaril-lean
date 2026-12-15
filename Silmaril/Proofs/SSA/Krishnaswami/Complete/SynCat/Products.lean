module

public import Silmaril.SSA.Krishnaswami.Complete.SynCat.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/SynCat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

variable {S : Sig}

open Tm

namespace Syn

theorem proof_pairHom_fst {T X Y : Syn S} (f : T ⟶ X) (g : T ⟶ Y) :
    pairHom f g ≫ mk (pr₁ (.var .z)) = f := by
  induction f using ind with | h f => ?_
  induction g using ind with | h g => ?_
  refine mk_eq_mk.2 ?_
  simp only [tmnorm]
  exact PEqv.pr₁_pair f g

theorem proof_pairHom_snd {T X Y : Syn S} (f : T ⟶ X) (g : T ⟶ Y) :
    pairHom f g ≫ mk (pr₂ (.var .z)) = g := by
  induction f using ind with | h f => ?_
  induction g using ind with | h g => ?_
  refine mk_eq_mk.2 ?_
  simp only [tmnorm]
  exact PEqv.pr₂_pair f g

theorem proof_pairHom_eta {T X Y : Syn S} (m : T ⟶ (Ty.prod X Y : S.Ty)) :
    m = pairHom (m ≫ mk (pr₁ (.var .z))) (m ≫ mk (pr₂ (.var .z))) := by
  induction m using ind with | h m => ?_
  refine mk_eq_mk.2 ?_
  simp only [tmnorm]
  exact (PEqv.pair_eta m).symm

end Syn

end SSA
