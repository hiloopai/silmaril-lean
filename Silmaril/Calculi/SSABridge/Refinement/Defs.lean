module

public import Silmaril.Calculi.SSABridge.Ghosts.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-! # Substitution and refined judgments over native LetParIter computations -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Parallel

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)
  {Γ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

open Isotope.LetParIter
open Isotope.LetParIter.Institution (Expr)
open SSA SSA.Ref

/-- A simultaneous substitution carrying exact native typing at each slot. -/
def images {Δ : SSA.Ctx S} : {Γ : SSA.Ctx S} → SSA.Subst Γ Δ → (i : Fin Γ.length) →
    Expr (extended I) (.nil : Isotope.Ctx Empty _) (context Δ) ((context Γ).get i)
  | [], _, i => Fin.elim0 i
  | _ :: _, σ, i => Fin.cases ((enriched I).value (σ .z)) (images (fun _ x => σ (.s x))) i

def substitute {Δ : SSA.Ctx S} (σ : SSA.Subst Γ Δ) (a : Typed (extended I) Γ A) :
    Typed (extended I) Δ A :=
  ⟨_, Typing.bsubst (fun i => (images I σ i).typing) a.typing⟩

/-- Region validity on arbitrary native code of the required result type. -/
def holdsRegion (m : Mode) (K : LTyR I Γ L) (a : Typed (extended I) Γ L.erase)
    (p : Assn I Γ) (ε : Fx) : Prop :=
  ∀ γ, I.M.HoldsL m ε (Nom.supp γ) (run I a γ) (p.sat γ) (K.post γ) K.fx

/-- A label also has a bound argument with its own assertion and effect. -/
def holdsLabel {M : S.LTy} (m : Mode) (K : LTyR I Γ L)
    (a : Typed (extended I) (M.erase :: Γ) L.erase) (J : LTyR I Γ M) : Prop :=
  ∀ γ e, I.M.HoldsL m (J.fx e) (Nom.supp γ ∪ Nom.supp e) (run I a (γ, e))
    (J.at γ e) (K.post γ) K.fx

/-- Interpret each source judgment on the compiled native trees. Equalities
require partial validity of both endpoints and framed machine agreement. -/
def holds {𝓔 : EffAlg I} : Judg I 𝓔 → Prop
  | .reg m K r p ε => holdsRegion I m K (compile I r) p (𝓔.fx ε)
  | .lab m K t J => holdsLabel I m K (compile I t) J
  | .eqReg K r s p =>
      holdsRegion I .part K (compile I r) p Fx.none ∧
      holdsRegion I .part K (compile I s) p Fx.none ∧
      ∀ γ, I.M.Agree (run I (compile I r) γ) (run I (compile I s) γ) (p.sat γ)
  | .eqLab K t u J =>
      holdsLabel I .part K (compile I t) (J.set Fx.none) ∧
      holdsLabel I .part K (compile I u) (J.set Fx.none) ∧
      ∀ γ e, I.M.Agree (run I (compile I t) (γ, e)) (run I (compile I u) (γ, e)) (J.at γ e)

end Silmaril.Calculi.SSABridge.Parallel
