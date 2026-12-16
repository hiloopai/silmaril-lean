module

public import Silmaril.SSA.ExecGhost.Syntax.Defs
import Silmaril.Proofs.SSA.ExecGhost.Syntax

/-! # Exact domain and action preservation of scoped erasure in *ssa-v2* -/

public section

namespace SSA.ExecGhost

open Nom Ref

variable {S : Sig} {Γ Δ : Ctx S} {s : Scope Γ Δ} {A : S.Ty}

theorem scope_inv (s : Scope Γ Δ) : PRen.Inv s.embed s.drop :=
  Proofs.scope_inv s

theorem scope_sec (s : Scope Γ Δ) : PRen.Sec s.drop s.embed :=
  Proofs.scope_sec s

theorem computational_iff (v : Tm S .pure Γ A) (s : Scope Γ Δ) :
    (v.pren s.drop).isSome ↔ Computational s v :=
  Proofs.computational_iff v s

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {l : S.LTy} {P : S.CTy}

theorem operand_eq {v : Tm S .pure Γ A} {w : Tm S .pure Δ A}
    (h : v.pren s.drop = some w) (γ : I.env Γ) :
    I.val v γ = I.val w (I.renEnv s.embed γ) :=
  Proofs.operand_eq h γ

theorem env_ghost (s : Scope Γ Δ) (γ : I.env Γ) (a : I.ty A) :
    I.renEnv (s.ghost (A := A)).embed (γ, a) = I.renEnv s.embed γ :=
  Proofs.env_ghost s γ a

/-- Exactly the terms of the separated language have an erasure. -/
theorem erase_defined (r : CTm T Γ l P) (s : Scope Γ Δ) :
    (eraseScoped r s).isSome ↔ Separated r s :=
  Proofs.erase_defined r s

/-- All actions surviving the check are kept, including specification
actions. The output has no observation or retired ghost formers. -/
theorem erase_admits (act : S.EOp → Prop) {r : CTm T Γ l P} {u : CTm (unmarked T) Δ l P}
    (h : eraseScoped r s = some u) : Admits act False u ↔ Admits act True r :=
  Proofs.erase_admits act h

theorem separated_current {r : CTm T Γ l P} (ok : Separated r s) :
    Admits (fun _ => True) True r :=
  Proofs.separated_current ok

end SSA.ExecGhost
