module

public import Silmaril.SSA.FreydInstitution.Defs

import Silmaril.Proofs.SSA.FreydInstitution.Terms

@[expose] public section
namespace Silmaril.SSA.FreydInstitution

open CategoryTheory _root_.SSA
open Silmaril.SSA.CalculusInstitution

universe u v w
variable {S T : Sig} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedElgotFreyd.{w} V}

theorem interp_tab (I : Interp S K) (M : S.LTy) (r : Reg S (M.erase :: Γ) L) :
    I.interpL (LTm.tab M r) = I.interpL r :=
  Proofs.SSA.FreydInstitution.interp_tab I M r

theorem interp_restore (I : Interp S K) (a : Code Γ L P) :
    I.interpL (restore L P a) = I.ofExt P (I.interp a) :=
  Proofs.SSA.FreydInstitution.interp_restore I a

theorem D_restore (a : Code Γ L P) : Eqv (restore L P a).D a :=
  Proofs.SSA.FreydInstitution.D_restore a

theorem interp_mapCode (f : SigMap S T) (I : Interp T K) (a : Code Γ L P) :
    HEq ((Freyd.restrict f I).interp a) (I.interp (mapCode f L P a)) :=
  Proofs.SSA.FreydInstitution.interp_mapCode f I a

theorem D_natural (f : SigMap S T) (r : LTm S Γ L P) :
    Eqv (f.ltm r).D (mapCode f L P r.D) :=
  Proofs.SSA.FreydInstitution.D_natural f r

theorem mapCode_congr (f : SigMap S T) {a b : Code Γ L P} (h : Eqv a b) :
    Eqv (mapCode f L P a) (mapCode f L P b) :=
  Proofs.SSA.FreydInstitution.mapCode_congr f h

theorem restore_natural (f : SigMap S T) (a : Code Γ L P) :
    LEqv (f.ltm (restore L P a)) (restore (f.lty L) (f.cty P) (mapCode f L P a)) :=
  Proofs.SSA.FreydInstitution.restore_natural f a

theorem restore_D (r : LTm S Γ L P) : LEqv (restore L P r.D) r :=
  LEqv.iff_D.mpr (D_restore r.D)

theorem restore_iff {a b : Code Γ L P} : LEqv (restore L P a) (restore L P b) ↔ Eqv a b :=
  ⟨fun h => (D_restore a).symm.trans ((LEqv.iff_D.mp h).trans (D_restore b)),
    fun h => LEqv.iff_D.mpr ((D_restore a).trans (h.trans (D_restore b).symm))⟩

/-- D is onto all direct computation classes of the encoded type.
The inverse uses syntax alone, with no choice of representatives. -/
def codeEquiv (Γ : Ctx S) (L : S.LTy) (P : S.CTy) :
    LabelClass Γ L P ≃ CodeClass Γ L P where
  toFun := Quotient.map LTm.D (fun _ _ h => LEqv.iff_D.mp h)
  invFun := Quotient.map (restore L P) (fun _ _ h => restore_iff.mpr h)
  left_inv := fun r => Quotient.inductionOn r (fun x => Quotient.sound (restore_D x))
  right_inv := fun a => Quotient.inductionOn a (fun x => Quotient.sound (D_restore x))

def mapLabel (f : SigMap S T) :
    LabelClass Γ L P → LabelClass (f.ctx Γ) (f.lty L) (f.cty P) :=
  Quotient.map f.ltm (fun _ _ h => Freyd.map_leqv f h)

def mapEncoded (f : SigMap S T) :
    CodeClass Γ L P → CodeClass (f.ctx Γ) (f.lty L) (f.cty P) :=
  Quotient.map (mapCode f L P) (fun _ _ h => mapCode_congr f h)

theorem codeEquiv_natural (f : SigMap S T) (r : LabelClass Γ L P) :
    codeEquiv _ _ _ (mapLabel f r) = mapEncoded f (codeEquiv Γ L P r) :=
  Quotient.inductionOn r fun x => Quotient.sound (D_natural f x)

theorem inverse_natural (f : SigMap S T) (a : CodeClass Γ L P) :
    mapLabel f ((codeEquiv Γ L P).symm a) = (codeEquiv _ _ _).symm (mapEncoded f a) :=
  Quotient.inductionOn a fun x => Quotient.sound (restore_natural f x)

end Silmaril.SSA.FreydInstitution
