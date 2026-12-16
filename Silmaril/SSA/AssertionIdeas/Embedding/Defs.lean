module

public import Silmaril.SSA.AssertionIdeas.Abstract.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

/-!
# Neel Krishnaswami's λ_lab and λ_iter in the guarded language

Use the port's translation `D` on every region and label. Reify
Krishnaswami's direct interpreter in the indexed combinators.
An effect symbol may expand to any term, including a guarded return.
-/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Abstract

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Tests.{u,v,w} V} {Op : V → V → Type w} {S : Sig}

/-- Interpret base types and pure symbols in the fixed pure category.
Interpret computation symbols by syntax, uniformly in the model. -/
structure Symbols (G : Tests V) (Op : V → V → Type w) (S : Sig) where
  base : S.Base → V
  pop (p : S.POp) : (S.psrc p).interp base ⟶ (S.ptrg p).interp base
  eop (f : S.EOp) : Code G Op ((S.esrc f).interp base) ((S.etrg f).interp base)

namespace Symbols

variable (B : Symbols G Op S)

def interpret (M : Model.{u,v,w,z} G Op) : Interp S M.K :=
  ⟨B.base, B.pop, fun i => eval M (B.eop i)⟩

abbrev ty (A : S.Ty) : V := A.interp B.base

@[reducible] def ctx : Ctx S → V
  | [] => 𝟙_ V
  | A :: Γ => ctx Γ ⊗ B.ty A

def proj : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → (B.ctx Γ ⟶ B.ty A)
  | _ :: Γ, _, .z => snd (B.ctx Γ) _
  | A :: Γ, _, .s x => fst (B.ctx Γ) (B.ty A) ≫ proj x

def direct : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Code G Op (B.ctx Γ) (B.ty A)
  | _, _, _, .var x => .pure (B.proj x)
  | _, _, _, .pop p a => .bind (direct a) (.pure (snd _ _ ≫ B.pop p))
  | _, _, _, .eop f a => .bind (direct a) (.reidx (snd _ _) (B.eop f))
  | _, _, _, .let_ a b => .bind (direct a) (direct b)
  | _, _, _, .unit => .pure (toUnit _)
  | _, _, _, .pair a b =>
      .bind (direct a) (.bind (.reidx (fst _ _) (direct b))
        (.pure (lift (fst _ _ ≫ snd _ _) (snd _ _))))
  | _, _, _, .letpair a c => .bind (direct a) (.reidx (Interp.unpair _ _ _) (direct c))
  | _, _, _, .inl a => .bind (direct a) (.pure (snd _ _ ≫ Distributive.inl _ _))
  | _, _, _, .inr a => .bind (direct a) (.pure (snd _ _ ≫ Distributive.inr _ _))
  | _, _, _, .case a b c => .bind (direct a) (.branch (direct b) (direct c))
  | _, _, _, .abort a => .bind (direct a) .abort
  | _, _, _, .iter a b => .bind (direct a) (.iter (direct b))

def label {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    Code G Op (B.ctx (P.ext Γ)) (B.ty L.erase) := B.direct t.D

end Symbols
end Silmaril.SSA.AssertionIdeas.Abstract
