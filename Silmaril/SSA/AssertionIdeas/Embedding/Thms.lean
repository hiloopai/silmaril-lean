module

public import Silmaril.SSA.AssertionIdeas.Embedding.Defs
public import Silmaril.SSA.Krishnaswami.Cat.HEqCongr.Thms
import Silmaril.Proofs.SSA.AssertionIdeas.Embedding.Thms

/-! # Guarded abstract completeness for the source calculi -/

public section
namespace Silmaril.SSA.AssertionIdeas.Abstract

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.AssertionIdeas.Abstract
universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Tests.{u,v,w} V} {Op : V → V → Type w} {S : Sig}
  (B : Symbols G Op S) (M : Model.{u,v,w,z} G Op)
  {Γ : Ctx S} {ε : Eff} {A : S.Ty} {P : S.CTy} {L : S.LTy}

theorem ctx_eq (Γ : Ctx S) : B.ctx Γ = (B.interpret M).ctx Γ :=
  Proofs.SSA.AssertionIdeas.Abstract.ctx_eq B M Γ

theorem eval_direct (t : Tm S ε Γ A) : HEq (eval M (B.direct t)) ((B.interpret M).interp t) :=
  Proofs.SSA.AssertionIdeas.Abstract.eval_direct B M t

theorem eval_label (t : LTm S Γ L P) : HEq (eval M (B.label t)) ((B.interpret M).interpL t) :=
  Proofs.SSA.AssertionIdeas.Abstract.eval_label B M t

variable {T : Theory G Op}

/-- The comparison uses the port's label interpreter, including the
reversal of input and output types for a record of labels. -/
theorem targetA_lab (t s : LTm S Γ L P) :
    Der T (B.label t) (B.label s) ↔
      ∀ N : Model.{u,v,w,max u v w} G Op, Models N T →
        (B.interpret N).interpL t = (B.interpret N).interpL s :=
  Proofs.SSA.AssertionIdeas.Abstract.targetA_lab B t s

/-- The entry condition on a label includes its incoming argument.
Krishnaswami's D identifies the stoup with the direct result. -/
theorem targetA_at (p : G.Pred (B.ctx (P.ext Γ))) (t s : LTm S Γ L P) :
    Der T (.gate p (B.label t)) (.gate p (B.label s)) ↔
      ∀ N : Model.{u,v,w,max u v w} G Op, Models N T →
        N.gate (ctx_eq B N (P.ext Γ) ▸ p) ((B.interpret N).interp t.D) =
        N.gate (ctx_eq B N (P.ext Γ) ▸ p) ((B.interpret N).interp s.D) :=
  Proofs.SSA.AssertionIdeas.Abstract.targetA_at B p t s

theorem preserves_lab {t s : LTm S Γ L P} (eq : LEqv t s) :
    Der T (B.label t) (B.label s) :=
  Proofs.SSA.AssertionIdeas.Abstract.preserves_lab B eq

/-- Dispatch to the current exit after a direct computation. The
round trip is derivable in the guarded language. -/
theorem dispatch (L : S.LTy) (a : Tm S ε Γ L.erase) :
    Der T (B.label (a.C (LTm.dispatch L (.var .z) .stoup))) (B.direct a) :=
  Proofs.SSA.AssertionIdeas.Abstract.dispatch B L a

end Silmaril.SSA.AssertionIdeas.Abstract
