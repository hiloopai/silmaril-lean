module

public import Silmaril.SSA.BasePreservation.BindBeta.Defs
import Silmaril.Proofs.SSA.BasePreservation.BindBeta.Parallel
import Silmaril.Proofs.SSA.BasePreservation.BindBeta.Rewrite

/-!
# Introducing value binders with active read-only invariance

New S7 proofs for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-bind-beta.md`.
-/

public section

namespace SSA.BasePreservation.BindBeta

open Ref SSA.Std Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg}
  {μ : Mode} {ε : Fx} {A B : sig.Ty}

/-- Pull the code back along a section. The assertions can use another
substitution if it recovers the extended environment on each inhabited input. -/
theorem graph {σ τ : Subst Γ Δ} {ι : Subst Δ Γ} {D : Assn (model N) Δ}
    (d : Proven (.reg μ L r P ε)) (inv : σ.comp ι = Subst.id Γ)
    (hp : D.Entails (P.substS τ))
    (hg : ∀ δ, (D.sat δ).Nonempty → (model N).substEnv ι ((model N).substEnv τ δ) = δ) :
    Proven (.reg μ (L.substS τ) (r.subst σ) D ε) :=
  Proofs.graph d inv hp hg

/-- The new parameter is the value of the actual argument on entry. -/
theorem one {σ : Subst Γ (A :: Γ)} {v : Tm sig .pure Γ A} (d : Proven (.reg μ L r P ε))
    (h : σ.comp ((Subst.id Γ).cons v) = Subst.id Γ) :
    Proven (.reg μ L.wk (r.subst σ) (P.wk.and (Assn.eqTop v)) ε) :=
  Proofs.one d h

/-- Both fields of the eliminated pair are available in the body. -/
theorem two {σ : Subst Γ (B :: A :: Γ)} {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B}
    (d : Proven (.reg μ L r P ε)) (h : σ.comp (((Subst.id Γ).cons v).cons w) = Subst.id Γ) :
    Proven (.reg μ L.wk.wk (r.subst σ) (P.wk.wk.and (Assn.pairTop (.pair v w))) ε) :=
  Proofs.two d h

/-- Redirect even a non-leading variable to the new parameter. -/
theorem selected (x : Var Γ A) : aliasVar x x = .z := Proofs.selected x

theorem alias_section (x : Var Γ A) : (aliasSubst x).comp ((Subst.id Γ).cons (.var x)) = Subst.id Γ :=
  Proofs.alias_section x

/-- Combine two sections, weakening the second actual beneath the first binder. -/
theorem pair_section {σ : Subst Γ (A :: Γ)} {τ : Subst (A :: Γ) (B :: A :: Γ)}
    {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B}
    (h : σ.comp ((Subst.id Γ).cons v) = Subst.id Γ)
    (k : τ.comp ((Subst.id (A :: Γ)).cons w.wk) = Subst.id (A :: Γ)) :
    (σ.comp τ).comp (((Subst.id Γ).cons v).cons w) = Subst.id Γ :=
  Proofs.pair_section h k

/-- Recover the unrestricted value contraction. -/
theorem Insert.step (c : Insert r s) : RootBeta.ValueStep s r := Proofs.step c

/-- Introduce any of the five binders at the original mode and grade.
The equation has the expanded spelling on the left. -/
theorem Insert.expand (c : Insert r s) (d : Proven (.reg μ L r P ε)) :
    Proven (.reg μ L s P ε) ∧ Proven (.eqReg L s r P) :=
  Proofs.expand c d

/-- Rewrite a section's actual argument. Only enabled environments
must agree. No typing of the second spelling is required. -/
theorem change_arg {σ : Subst Γ (A :: Γ)} {v w : Tm sig .pure Γ A}
    (h : σ.comp ((Subst.id Γ).cons v) = Subst.id Γ)
    (eq : ∀ γ, (P.sat γ).Nonempty → (model N).val v γ = (model N).val w γ)
    (d : Proven (.reg μ L r P ε)) :
    Proven (.reg μ L ((r.subst σ).subst₁ w) P ε) ∧ Proven (.eqReg L r ((r.subst σ).subst₁ w) P) :=
  Proofs.change_arg h eq d

theorem ThroughPar.rename (h : ThroughPar r s) (ρ : Ren Γ Δ) (hi : ∀ X, Function.Injective (@ρ X)) :
    ThroughPar (r.ren ρ) (s.ren ρ) :=
  Proofs.renameAll h ρ hi

/-- In particular the two computation trees agree in every environment. -/
theorem ThroughPar.reverse (h : ThroughPar r s) : RootBeta.InParallel s r := Proofs.reverse h

/-- Both threads and the continuation may change, recursively. -/
theorem ThroughPar.iff (h : ThroughPar r s) : Proven (.reg μ L r P ε) ↔ Proven (.reg μ L s P ε) :=
  Proofs.par_iff h

end SSA.BasePreservation.BindBeta
