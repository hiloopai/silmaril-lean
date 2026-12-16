module

public import Silmaril.SSA.BasePreservation.Parameters.Defs

/-!
# Soundness when the caller knows additional names

Factor both continuations off the statement as in Neel Krishnaswami's
`Ref.AgreeReg.replace`. Compare the two prefixes on the parameter
environment before supplying the caller's frame and continuation.
-/

public section

namespace SSA.BasePreservation.Parameters.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty}

theorem statement_subst (P : Assn (model N) Γ) (Q : Assn (model N) (A :: Addr :: Γ))
    (r : RTm (model N) (A :: Γ) l .reg) (σ : Subst Γ Δ) :
    (statement P Q r).subst σ = statement (P.substS σ) (Q.substS σ.lift.lift) (r.subst σ.lift) := by
  simp only [statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift]

private theorem statement_den (P : Assn (model N) Γ) (Q : Assn (model N) (A :: Addr :: Γ))
    (r : RTm (model N) (A :: Γ) l .reg) (γ : (model N).env Γ) :
    (statement P Q r).den γ = Tree.bind ((RTm.specTm P Q).den γ) ((RTm.lam r).den γ) := by
  simp only [statement, RTm.den, Tree.bind_assoc, Tree.ret_bind]
  congr 1
  funext u
  congr 1
  funext y
  congr 1
  funext x
  rw [RTm.den_ren, Model.renEnv_lift, Model.renEnv_wk, RTm.den_ren, Model.renEnv_lift,
    Model.renEnv_wk, Model.val_var]
  rfl

variable {p : Code N Γ}

private theorem producers (h : p.typing.Valid) : AgreeReg p.c (RTm.specTm p.P p.Q) p.P := by
  let relay : RTm (model N) (p.A :: Γ) (.arr p.A) .reg := .app .stoup (.var .z)
  have e := AgreeReg.replace (F := .emp) Std.equivariant Std.noInvent Heap.w1 (fun x => ⟨x, rfl⟩)
    h p.nb p.exactPre p.uniquePost relay
  rw [SSA.Std.star_emp] at e
  intro γ
  have he := e γ
  change (model N).M.Agree (Tree.bind (p.c.den γ) ((RTm.lam relay).den γ))
    ((statement p.P p.Q relay).den γ) (p.P.sat γ) at he
  have er : (RTm.lam relay).den γ = Tree.ret := by
    funext x
    simp only [relay, RTm.den, Model.val, Model.var]
  rwa [statement_den, er, Tree.bind_ret, Tree.bind_ret] at he

/-- No hypothesis on which names the caller's continuation uses. -/
theorem agree (a : Call p Δ) (h : p.typing.Valid) :
    AgreeReg (.slet (.lam a.r) (p.c.subst a.args))
      (statement (p.P.substS a.args) (p.Q.substS a.args.lift.lift) a.r) ((p.P.substS a.args).star a.F) := by
  have pref := ((producers h).substS a.args).frame a.F
  have sp : (RTm.specTm p.P p.Q).subst a.args =
      RTm.specTm (p.P.substS a.args) (p.Q.substS a.args.lift.lift) := by
    simp only [RTm.specTm, RTm.exit, RTm.subst, csubst, subst_skip, Tm.subst, Subst.lift, Tm.up_pure]
  rw [sp] at pref
  intro δ
  rw [statement_den]
  exact Machine.Agree.prefix (Machine.withGhost_equivariant Std.equivariant)
    (Machine.withGhost_noInvent Std.noInvent Heap.w1) ((p.c.subst a.args).supports_den δ)
    ((RTm.specTm _ _).supports_den δ) ((RTm.lam a.r).funSupports_den δ) (pref δ)

end SSA.BasePreservation.Parameters.Proofs
