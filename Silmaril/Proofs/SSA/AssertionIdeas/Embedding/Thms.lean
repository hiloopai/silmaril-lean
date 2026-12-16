module

public import Silmaril.SSA.AssertionIdeas.Embedding.Defs
public import Silmaril.SSA.Krishnaswami.Cat.HEqCongr.Thms

/-! # Guarded abstract completeness for the source calculi -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Abstract

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.AssertionIdeas.Abstract
universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Tests.{u,v,w} V} {Op : V → V → Type w} {S : Sig}
  (B : Symbols G Op S) (M : Model.{u,v,w,z} G Op)
  {Γ : Ctx S} {ε : Eff} {A : S.Ty} {P : S.CTy} {L : S.LTy}

theorem ctx_eq (Γ : Ctx S) : B.ctx Γ = (B.interpret M).ctx Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => exact HEqC.tensor_eq ih rfl

private theorem proj_eq (x : Var Γ A) : HEq (B.proj x) ((B.interpret M).var x) := by
  induction x with
  | z => exact HEqC.snd (ctx_eq B M _) rfl
  | s x ih =>
    simp only [Symbols.proj, Interp.var]
    exact HEqC.comp (HEqC.tensor_eq (ctx_eq B M _) rfl) (ctx_eq B M _) rfl
      (HEqC.fst (ctx_eq B M _) rfl) ih

theorem eval_direct (t : Tm S ε Γ A) : HEq (eval M (B.direct t)) ((B.interpret M).interp t) := by
  induction t <;> simp only [Symbols.direct, eval, Interp.interp, Interp.unpair]
  all_goals repeat' first
    | assumption
    | rfl
    | exact ctx_eq B M _
    | exact proj_eq B M _
    | apply M.K.bind_heq
    | apply M.K.pure_heq
    | apply M.K.reidx_heq
    | apply M.K.case_heq
    | apply M.K.abort_heq
    | apply M.K.iter_heq
    | apply HEqC.tensor_eq
    | apply HEqC.lift
    | apply HEqC.comp
    | apply HEqC.snd
    | apply HEqC.fst
    | apply HEqC.toUnit

theorem eval_label (t : LTm S Γ L P) : HEq (eval M (B.label t)) ((B.interpret M).interpL t) := by
  rw [← (B.interpret M).interp_D]
  cases P <;> exact eval_direct B M t.D

private theorem agree_iff {X Y : Sort z} {f g : X} {f' g' : Y}
    (hf : HEq f f') (hg : HEq g g') : f = g ↔ f' = g' :=
  ⟨fun h => eq_of_heq (hf.symm.trans ((heq_of_eq h).trans hg)),
   fun h => eq_of_heq (hf.trans ((heq_of_eq h).trans hg.symm))⟩

private theorem gate_heq {D E F : V} (h : D = E) (p : G.Pred D)
    {f : M.K.Hom D F} {g : M.K.Hom E F} (e : HEq f g) :
    HEq (M.gate p f) (M.gate (h ▸ p) g) := by
  subst E
  rw [eq_of_heq e]

variable {T : Theory G Op}

/-- The comparison uses the port's label interpreter, including the
reversal of input and output types for a record of labels. -/
theorem targetA_lab (t s : LTm S Γ L P) :
    Der T (B.label t) (B.label s) ↔
      ∀ N : Model.{u,v,w,max u v w} G Op, Models N T →
        (B.interpret N).interpL t = (B.interpret N).interpL s := by
  rw [targetA]
  exact forall_congr' fun N => imp_congr_right fun _ =>
    agree_iff (eval_label B N t) (eval_label B N s)

/-- The entry condition on a label includes its incoming argument.
Krishnaswami's D identifies the stoup with the direct result. -/
theorem targetA_at (p : G.Pred (B.ctx (P.ext Γ))) (t s : LTm S Γ L P) :
    Der T (.gate p (B.label t)) (.gate p (B.label s)) ↔
      ∀ N : Model.{u,v,w,max u v w} G Op, Models N T →
        N.gate (ctx_eq B N (P.ext Γ) ▸ p) ((B.interpret N).interp t.D) =
        N.gate (ctx_eq B N (P.ext Γ) ▸ p) ((B.interpret N).interp s.D) := by
  rw [targetA]
  refine forall_congr' fun N => imp_congr_right fun _ => ?_
  exact agree_iff (gate_heq N (ctx_eq B N _) p (eval_direct B N t.D))
    (gate_heq N (ctx_eq B N _) p (eval_direct B N s.D))

theorem preserves_lab {t s : LTm S Γ L P} (eq : LEqv t s) :
    Der T (B.label t) (B.label s) := by
  exact (targetA_lab B t s).mpr fun N _ => (B.interpret N).sound_lab eq

/-- Dispatch to the current exit after a direct computation. The
round trip is derivable in the guarded language. -/
theorem dispatch (L : S.LTy) (a : Tm S ε Γ L.erase) :
    Der T (B.label (a.C (LTm.dispatch L (.var .z) .stoup))) (B.direct a) := by
  apply targetA.mpr
  intro N _
  exact (agree_iff (eval_label B N _) (eval_direct B N a)).mpr
    ((B.interpret N).interpL_C_dispatch L a)

end Silmaril.Proofs.SSA.AssertionIdeas.Abstract
