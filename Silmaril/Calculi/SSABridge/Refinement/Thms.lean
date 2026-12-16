module

public import Silmaril.Calculi.SSABridge.Refinement.Defs
import Silmaril.Proofs.Calculi.SSABridge.Refinement
import Silmaril.Proofs.Calculi.SSABridge.GhostInclusion

/-! # Neel Krishnaswami's refinement judgments on native LetParIter code -/

public section

namespace Silmaril.Calculi.SSABridge.Parallel

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)
  {Γ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

open SSA SSA.Ref

variable {Δ : SSA.Ctx S}

/-- An extension of the ordinary compilation, up to relabeling of instructions. -/
theorem compile_lower (t : RTm I Γ L P) {c : Code S (P.ext Γ).length} (h : lower t = some c) :
    (compile I t).term = c.mapInstr FullOp.base :=
  Proofs.compile_lower I t h

theorem compile_ofLab (t : LTm S Γ L P) :
    (compile I (ofLab I t)).term = (toParIter t.D).mapInstr FullOp.base :=
  compile_lower I _ (lower_ofLab I t)

theorem run_substitute (σ : SSA.Subst Γ Δ) (a : Typed (extended I) Γ A) (γ : I.env Δ) :
    run I (substitute I σ a) γ = run I a (I.substEnv σ γ) :=
  Proofs.run_substitute I σ a γ

/-- Substitution commutes with compilation at every input, including when
substitution transforms the assertions embedded in instructions. -/
theorem compile_subst (t : RTm I Γ L P) (σ : SSA.Subst Γ Δ) (γ : I.env (P.ext Δ)) :
    run I (compile I (t.subst σ)) γ = run I (substitute I (P.extSubst σ) (compile I t)) γ :=
  Proofs.compile_subst I t σ γ

/-- Literal commutation also holds on the ordinary instruction set. -/
theorem compile_subst_term (t : RTm I Γ L P) {c : Code S (P.ext Γ).length}
    (h : lower t = some c) (σ : SSA.Subst Γ Δ) :
    (compile I (t.subst σ)).term = (substitute I (P.extSubst σ) (compile I t)).term :=
  Proofs.compile_subst_term I t h σ

theorem compile_slet {M : S.LTy} (t : RTm I Γ L (.lab M)) (u : RTm I Γ M P) :
    compile I (.slet t u) = bindLabel P (compile I u) (compile I t) :=
  Proofs.compile_slet I t u

theorem compile_ssubst {M : S.LTy} (t : RTm I Γ L (.lab M)) (u : RTm I Γ M P)
    (γ : I.env (P.ext Γ)) :
    run I (compile I (u.ssubst t)) γ = run I (bindLabel P (compile I u) (compile I t)) γ :=
  Proofs.compile_ssubst I t u γ

/-- Preserve and reflect semantic validity for all four kinds of judgments. -/
theorem holds_iff {𝓔 : EffAlg I} (j : Judg I 𝓔) : holds I j ↔ j.Valid :=
  Proofs.holds_iff I j

/-- Apply Neel's soundness theorem with the same machine, state algebra,
instruction specifications and user equations as in the source. -/
theorem holds_of_der {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : SSA.Ctx S} {l : S.LTy} (K : LTyR I Γ l) (r s : RTm I Γ l .reg) (p : Assn I Γ),
      Sg.ax K r s p → EqReg K r s p) {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : holds I j :=
  (holds_iff I j).2 (Der.sound hE hI hW1 hW2 hSg hAx h)

end Silmaril.Calculi.SSABridge.Parallel
