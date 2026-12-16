module

public import Silmaril.Calculi.SSABridge.Spawn.Defs
import Silmaril.Proofs.Calculi.SSABridge.Spawn
import Silmaril.Proofs.Calculi.SSABridge.SpawnSubst

/-! # Native interpretation of Neel Krishnaswami's spawning calculus -/

public section

namespace Silmaril.Calculi.SSABridge.Spawn

open SSA SSA.Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : SSA.Sig} (I : Model N S W) {Γ Δ : SSA.Ctx S} {A : S.Ty} {L : S.LTy}

/-- Any upper bound on static nesting suffices. The dynamic run is unbounded. -/
theorem emit_den (t : STm I Γ L) (k : Nat) (h : depth I t ≤ k) (γ : I.env Γ) :
    run I (emit I t k h) γ = t.den γ :=
  Proofs.emit_den I t k h γ

/-- Equality includes the residual threads before the program is closed. -/
theorem compile_den (t : STm I Γ L) (γ : I.env Γ) :
    run I (compile I t) γ = t.den γ :=
  emit_den I t _ _ γ

theorem close_den (t : STm I Γ L) (γ : I.env Γ) :
    Machine.Sched.close (run I (compile I t) γ) = Machine.Sched.close (t.den γ) := by
  rw [compile_den]

theorem depth_subst (t : STm I Γ L) (σ : SSA.Subst Γ Δ) :
    depth I (subst I t σ) = depth I t :=
  Proofs.depth_subst I t σ

theorem den_subst (t : STm I Γ L) (σ : SSA.Subst Γ Δ) (δ : I.env Δ) :
    (subst I t σ).den δ = t.den (I.substEnv σ δ) :=
  Proofs.den_subst I t σ δ

theorem run_substitute {k : Nat} (σ : SSA.Subst Γ Δ)
    (a : Parallel.Typed (signature I k) Γ A) (δ : I.env Δ) :
    run I (substitute I σ a) δ = run I a (I.substEnv σ δ) :=
  Proofs.run_substitute I σ a δ

theorem compile_subst (t : STm I Γ L) (σ : SSA.Subst Γ Δ) (δ : I.env Δ) :
    run I (compile I (subst I t σ)) δ = run I (substitute I σ (compile I t)) δ := by
  rw [run_substitute, compile_den, compile_den, den_subst]

theorem holds_iff (K : LTyR I Γ L) (t : STm I Γ L) (p : Assn I Γ) :
    holds I K (compile I t) p ↔ ValidS K t p := by
  simp only [holds, compile_den, ValidS]

/-- With the source soundness hypotheses, closing the native program
satisfies the specified triple. This does not assert termination. -/
theorem close_triple {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : SSA.Ctx S} {l : S.LTy} (K : LTyR I Γ l) (r s : RTm I Γ l .reg) (p : Assn I Γ),
      Sg.ax K r s p → EqReg K r s p)
    {K : LTyR I Γ L} {t : STm I Γ L} {p : Assn I Γ} (d : DerS Sg 𝓔 K t p) (γ : I.env Γ) :
    I.M.Triple (Machine.Sched.close (run I (compile I t) γ)) (p.sat γ) (K.post γ) := by
  rw [compile_den]
  exact d.close_triple hE hI hW1 hW2 hSg hAx γ

end Silmaril.Calculi.SSABridge.Spawn
