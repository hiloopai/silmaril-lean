module

public import Silmaril.SSA.FreydInstitution.Defs

public section
namespace Silmaril.Proofs.SSA.FreydInstitution

open CategoryTheory _root_.SSA
open Silmaril.SSA.CalculusInstitution
open Silmaril.SSA.FreydInstitution

universe u v w
variable {S T : Sig} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedElgotFreyd.{w} V}

theorem interp_tab (I : Interp S K) (M : S.LTy) (r : Reg S (M.erase :: Γ) L) :
    I.interpL (LTm.tab M r) = I.interpL r := by
  rw [← I.interpL_dispatch_var M (LTm.tab M r), LTm.tab_wk]
  exact I.sound_lab ((LEqv.dispatch_tab M _ _).trans (.of_eq (LTm.wk₁_subst₁_var r)))

theorem interp_restore (I : Interp S K) (a : Code Γ L P) :
    I.interpL (restore L P a) = I.ofExt P (I.interp a) := by
  cases P with
  | reg => exact I.interpL_C_dispatch L a
  | lab M => exact (interp_tab I M _).trans (I.interpL_C_dispatch L a)

theorem D_restore (a : Code Γ L P) : Eqv (restore L P a).D a := by
  apply Syn.interp_eq_iff.mp
  have h := ((Syn.interp S).interp_D (restore L P a)).trans (interp_restore (Syn.interp S) a)
  cases P <;> exact h

private theorem D_heq (I : Interp S K) (r : LTm S Γ L P) :
    HEq (I.interp r.D) (I.interpL r) := by
  cases P <;> exact heq_of_eq (I.interp_D r)

private theorem interp_cast (I : Interp S K) {Γ' : Ctx S} {A B : S.Ty}
    (g : Γ = Γ') (h : A = B) (a : Tm S .imp Γ A) :
    HEq (I.interp (cast (congrArg₂ (Tm S .imp) g h) a)) (I.interp a) := by
  cases g
  cases h
  rfl

theorem interp_mapCode (f : SigMap S T) (I : Interp T K) (a : Code Γ L P) :
    HEq ((Freyd.restrict f I).interp a) (I.interp (mapCode f L P a)) := by
  exact (f.interp_tm I a).trans (interp_cast I (map_ext f Γ P) (f.erase L).symm (f.tm a)).symm

theorem D_natural (f : SigMap S T) (r : LTm S Γ L P) :
    Eqv (f.ltm r).D (mapCode f L P r.D) := by
  apply Syn.interp_eq_iff.mp
  let I := Syn.interp T
  exact eq_of_heq ((D_heq I (f.ltm r)).trans ((f.interp_ltm I r).symm.trans
    ((D_heq (Freyd.restrict f I) r).symm.trans (interp_mapCode f I r.D))))

theorem mapCode_congr (f : SigMap S T) {a b : Code Γ L P} (h : Eqv a b) :
    Eqv (mapCode f L P a) (mapCode f L P b) := by
  apply Syn.interp_eq_iff.mp
  let I := Syn.interp T
  exact (eq_iff_of_heq (interp_mapCode f I a) (interp_mapCode f I b)).mp
    ((Freyd.restrict f I).sound h)

theorem restore_natural (f : SigMap S T) (a : Code Γ L P) :
    LEqv (f.ltm (restore L P a)) (restore (f.lty L) (f.cty P) (mapCode f L P a)) := by
  apply LEqv.iff_D.mpr
  exact (D_natural f _).trans ((mapCode_congr f (D_restore a)).trans (D_restore _).symm)

end Silmaril.Proofs.SSA.FreydInstitution
