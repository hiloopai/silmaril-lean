module

public import Silmaril.Calculi.SSABridge.Refinement.Defs
public import Silmaril.Proofs.Calculi.SSABridge.TreeBinders

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open SSA SSA.Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)
  {Γ Δ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

private theorem images_eval (σ : SSA.Subst Γ Δ) (γ : I.env Δ) (i : Fin Γ.length) :
    evalWith I (fullInstructions I) (images I σ i).typing (environment I γ) =
      Tree.ret (environment I (I.substEnv σ γ) i) := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | cons B Γ ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (inject_den I ⟨_, parDerivation (σ .z)⟩ γ).trans (evaluate_value I (σ .z) γ)
    · exact ih (fun _ x => σ (.s x)) j

theorem run_substitute (σ : SSA.Subst Γ Δ) (a : Typed (extended I) Γ A) (γ : I.env Δ) :
    run I (substitute I σ a) γ = run I a (I.substEnv σ γ) := by
  unfold run
  apply congrArg
  exact eval_subst I (fullInstructions I) a.typing (fun i => (images I σ i).typing)
    _ _ (images_eval I σ γ)

set_option backward.isDefEq.respectTransparency false in
theorem compile_subst (t : RTm I Γ L P) (σ : SSA.Subst Γ Δ) (γ : I.env (P.ext Δ)) :
    run I (compile I (t.subst σ)) γ = run I (substitute I (P.extSubst σ) (compile I t)) γ := by
  rw [run_substitute, compile_den, compile_den]
  cases P with
  | reg => exact t.den_subst σ γ
  | lab M =>
    obtain ⟨γ, e⟩ := γ
    rw [CTy.extSubst, I.substEnv_lift]
    exact congrFun (t.den_subst σ γ) e

theorem compile_slet {M : S.LTy} (t : RTm I Γ L (.lab M)) (u : RTm I Γ M P) :
    compile I (.slet t u) = bindLabel P (compile I u) (compile I t) := by
  apply Option.some.inj
  rw [← emit_compile, Encoder.emit, emit_compile, emit_compile]
  rfl

theorem compile_ssubst {M : S.LTy} (t : RTm I Γ L (.lab M)) (u : RTm I Γ M P)
    (γ : I.env (P.ext Γ)) :
    run I (compile I (u.ssubst t)) γ = run I (bindLabel P (compile I u) (compile I t)) γ := by
  rw [← compile_slet, compile_den, compile_den]
  cases P with
  | reg => exact u.den_ssubst t γ
  | lab _ => exact congrFun (u.den_ssubst t γ.1) γ.2

set_option backward.isDefEq.respectTransparency false in
theorem holds_iff {𝓔 : EffAlg I} (j : Judg I 𝓔) : holds I j ↔ j.Valid := by
  cases j <;>
    simp only [holds, Judg.Valid, EqReg, EqLab, holdsRegion, holdsLabel,
      ValidReg, ValidLab, AgreeReg, AgreeLab, compile_region, compile_label]

end Silmaril.Calculi.SSABridge.Parallel.Proofs
