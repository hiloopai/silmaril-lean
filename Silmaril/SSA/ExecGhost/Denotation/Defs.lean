module

public import Silmaril.SSA.ExecGhost.Observation.Thms
public import Silmaril.SSA.ExecGhost.Syntax.Thms

/-! # Erased denotations in Neel Krishnaswami's model of threaded λ_lab -/

@[expose] public section

namespace SSA.ExecGhost

open Nom Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l : S.LTy}

/-- Total erasure on the separated language, independent of executability. -/
def erase {P : S.CTy} (r : CTm T Γ l P) (s : Scope Γ Δ) (ok : Separated r s) :
    CTm (unmarked T) Δ l P :=
  (eraseScoped r s).get ((erase_defined r s).mpr ok)

/-- The physical scheduler sees no annotations and receives only the
computational variables of the initial environment. -/
noncomputable def erasedTree (r : CTm T Γ l .reg) (s : Scope Γ Δ) (ok : Separated r s)
    (γ : I.env Γ) : Thread 𝔸 I.sig (I.lab l) :=
  Tree.forget ((erase r s ok).den (I.renEnv s.embed γ))

/-- The pinned signature singles out one choice action. Exclude its
entire kind, even if it has other arguments, and any additional kinds
rejected by the supplied signature attribute. -/
def executable (I : Model 𝔸 S W) (allow : S.EOp → Prop) (f : (actSigOf S I.base).Kind) : Prop :=
  f ≠ I.sched.ch.kind ∧ allow f

/-- Fix the computational environment and, at a label, the argument.
Compare every extension by ghost values with the same erased computation.
Uniformity concerns only a prefix leading to a productive head. -/
@[reducible] def UniformTerm (exec : (actSigOf S I.base).Kind → Prop) (s : Scope Γ Δ) :
    {P : S.CTy} → CTm T Γ l P → CTm (unmarked T) Δ l P → Prop
  | .lab _, t, u => ∀ δ x, Uniform (kinds exec) (fun γ => I.renEnv s.embed γ = δ)
      (fun γ => Tree.forget (t.den γ x)) (Tree.forget (u.den δ x))
  | .reg, t, u => ∀ δ, Uniform (kinds exec) (fun γ => I.renEnv s.embed γ = δ)
      (fun γ => Tree.forget (t.den γ)) (Tree.forget (u.den δ))

end SSA.ExecGhost
