module

public import Silmaril.SSA.BasePreservation.Escape.Thms

/-!
# Parameterized one-name replacement

A proposed rule change for (S2) of Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions.md` §§4.10, 6.1. See `NOTICES/KrishnaswamiSSA`.
The original `Ref.Der` and all action and equation tables stay unchanged.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.Parameters

open Ref SSA.Std BaseStructure BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

/-- Only the parameters of a producer occur in its input and output contracts. -/
structure Code (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) where
  A : sig.Ty
  P : Assn (model N) Γ
  Q : Assn (model N) (A :: Addr :: Γ)
  c : RTm (model N) Γ (.arr A) .reg
  ε : Fx
  nb : ε.nb
  exactPre : HeapTypicality.Exact P
  uniquePost : NoChoice Q

def Code.typing (p : Code N Γ) : Site.J N :=
  .reg .tot (.arr p.A (freshExit p.Q) .one) p.c p.P p.ε

/-- The continuation, final exit and frame can depend on *all* caller values. -/
structure Call (p : Code N Γ) (Δ : Ctx sig) where
  args : Subst Γ Δ
  l : sig.LTy
  L : LTyR (model N) Δ l
  F : Assn (model N) Δ
  r : RTm (model N) (p.A :: Δ) l .reg

variable {p : Code N Γ}

/-- The ordinary replacement data specialized at the call. -/
def Call.site (a : Call p Δ) (δ δ' : Fx) : Site N :=
  ⟨Δ, p.A, a.l, a.L, p.P.substS a.args, a.F, p.Q.substS a.args.lift.lift,
    p.c.subst a.args, a.r, p.ε, δ, δ', p.nb, fun _ => p.exactPre _, subst_noChoice p.uniquePost a.args⟩

def Call.subst {Θ : Ctx sig} (a : Call p Δ) (σ : Subst Δ Θ) : Call p Θ :=
  ⟨a.args.comp σ, a.l, a.L.substS σ, a.F.substS σ, a.r.subst σ.lift⟩

/-- The proposed base calculus. Keep every other inference. In replacement,
check the producer with its formal parameters and both endpoints at the call.
Identity arguments recover the pinned rule. No equation is added to the signature. -/
inductive Checked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : b ≠ .replace →
      Step (specs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Checked i) → Checked j
  | applyCode {Γ Δ : Ctx sig} {p : Code N Γ} (a : Call p Δ) (δ δ' : Fx) :
      Checked p.typing → Checked (a.site δ δ').left → Checked (a.site δ δ').right →
      Checked (a.site δ δ').equation

/-- A concrete final application with an original producer proof. The
two caller proofs may already have used parameterized replacement. -/
structure Last (N : Type) [DecidableEq N] [Infinite N] (j : Site.J N) where
  Γ : Ctx sig
  Δ : Ctx sig
  p : Code N Γ
  call : Call p Δ
  δ : Fx
  δ' : Fx
  producer : Proven p.typing
  left : Checked (call.site δ δ').left
  right : Checked (call.site δ δ').right
  conclusion : (call.site δ δ').equation = j

end SSA.BasePreservation.Parameters
