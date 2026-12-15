module

public import Silmaril.SSA.CalculusInstitution.Inline
public import Silmaril.SSA.CalculusInstitution.Freyd
import Silmaril.Proofs.SSA.CalculusInstitution.Inline

/-! # Signature substitution commutes with interpretation, including iter and fix -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory _root_.SSA

universe w v u i

namespace SigMap

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedElgotFreyd.{w} V} {S T : Sig} (f : SigMap S T) (I : Interp T K)

theorem interp_ctx (Γ : Ctx S) : (Freyd.restrict f I).ctx Γ = I.ctx (f.ctx Γ) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Inline.ctx f I Γ

theorem interp_lty (L : S.LTy) : (Freyd.restrict f I).lty L = I.lty (f.lty L) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Inline.lty f I L

theorem interp_tm {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((Freyd.restrict f I).interp a) (I.interp (f.tm a)) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Inline.interp f I a

theorem interp_pure {Γ : Ctx S} {A : S.Ty} (a : Tm S .pure Γ A) :
    HEq ((Freyd.restrict f I).interpP a) (I.interpP (f.tm a)) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Inline.interpP f I a

theorem interp_ltm {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq ((Freyd.restrict f I).interpL t) (I.interpL (f.ltm t)) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Inline.interpL f I t

end SigMap

namespace Freyd

variable {S : Sig} {ε : Eff}

def inlineIter (p : Sentence (direct ε) S) : Equation (direct ε) S :=
  SigMap.equation p.link p.equation

def inlineLab (p : Sentence labels S) : Equation labels S :=
  SigMap.labelEquation p.link p.equation

variable {H : Type i} (b : H → World.{w, v, u})

theorem sat_inlineIter (p : Sentence (direct ε) S) (M : (((iter ε).inFamily b).room S).Mod) :
    (((iter ε).inFamily b).room S).Sat M p ↔
      (((iter ε).inFamily b).room S).Sat M (inlineIter p).native :=
  eq_iff_of_heq (SigMap.interp_tm p.link M.as.2 p.equation.lhs)
    (SigMap.interp_tm p.link M.as.2 p.equation.rhs)

theorem sat_inlinePure (p : Sentence (direct .pure) S) (M : ((pure.inFamily b).room S).Mod) :
    ((pure.inFamily b).room S).Sat M p ↔ ((pure.inFamily b).room S).Sat M (inlineIter p).native :=
  eq_iff_of_heq (SigMap.interp_pure p.link M.as.2 p.equation.lhs)
    (SigMap.interp_pure p.link M.as.2 p.equation.rhs)

theorem sat_inlineLab (p : Sentence labels S) (M : ((lab.inFamily b).room S).Mod) :
    ((lab.inFamily b).room S).Sat M p ↔ ((lab.inFamily b).room S).Sat M (inlineLab p).native :=
  eq_iff_of_heq (SigMap.interp_ltm p.link M.as.2 p.equation.lhs)
    (SigMap.interp_ltm p.link M.as.2 p.equation.rhs)

end Freyd
end Silmaril.SSA.CalculusInstitution
