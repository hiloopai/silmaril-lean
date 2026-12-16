module

public import Silmaril.SSA.SSASharing.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

/-!
# Denotational correspondence

These corollaries use Neel Krishnaswami's `Interp.sound_lab` for every
interpretation in an indexed Elgot Freyd category. The syntax and size
API can be used without importing the categorical model.
-/

public section

universe w v u

namespace SSA.Sharing

open CategoryTheory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {C : IndexedElgotFreyd.{w} V} (I : Interp S C)
  {Γ K : Ctx S} {L M : S.LTy}

theorem interp_back (r : Reg S Γ L) :
    I.interpL ((back r).rgn.tr.ssubst (LTm.flat L)) = I.interpL r :=
  I.sound_lab (tr_back r)

theorem interp_back_lab (t : Lbl S Γ L M) :
    I.interpL ((back t).rgn.tr.ssubst (LTm.flat L)) =
      I.interpL (LTm.dispatch M (.var .z) t.wk) :=
  I.sound_lab (tr_back_lab t)

theorem interp_strict (r : Rgn S Γ K) :
    I.interpL (normalize r).ssa.rgn.tr = I.interpL r.tr :=
  I.sound_lab (strict_eqv r)

theorem interp_strict_link (t : Lbl S Γ L M) (b : Rgn S Γ (leaves M)) :
    I.interpL (link (M := M) (back t) (normalize b)).ssa.rgn.tr =
      I.interpL (Rgn.sletWh (leaves M) t.fam b).tr :=
  I.sound_lab (strict_link_eqv t b)

end SSA.Sharing
