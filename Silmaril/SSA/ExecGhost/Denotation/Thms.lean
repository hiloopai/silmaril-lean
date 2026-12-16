module

public import Silmaril.SSA.ExecGhost.Denotation.Defs
import Silmaril.Proofs.SSA.ExecGhost.Denotation

/-! # From syntactic separation to projection for Neel Krishnaswami's regions -/

public section

namespace SSA.ExecGhost

open Nom Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy}
  {s : Scope Γ Δ} {exec : (actSigOf S I.base).Kind → Prop}

/-- Erasure for labels and regions, including general fix and both
branches of fork. No safety premise enters this structural proof. -/
theorem term_uniform {r : CTm T Γ l P} {u : CTm (unmarked T) Δ l P}
    (h : eraseScoped r s = some u) (he : Admits exec True r) :
    UniformTerm (I := I) exec s r u :=
  Proofs.term_uniform h he

theorem erase_spec (r : CTm T Γ l P) (s : Scope Γ Δ) (ok : Separated r s) :
    eraseScoped r s = some (erase r s ok) := (Option.some_get _).symm

theorem erase_exec (act : S.EOp → Prop) (r : CTm T Γ l P) (s : Scope Γ Δ) (ok : Separated r s) :
    Admits act False (erase r s ok) ↔ Admits act True r :=
  erase_admits act (erase_spec r s ok)

theorem projects_region {r : CTm T Γ l .reg} (ok : Separated r s)
    (he : Admits exec True r) (γ : I.env Γ) :
    Projects (kinds exec) (Tree.forget (r.den γ))
      (Tree.forget ((erase r s ok).den (I.renEnv s.embed γ))) :=
  uniform_projects (term_uniform (erase_spec r s ok) he _) γ rfl

theorem projects_label {m : S.LTy} {r : CTm T Γ l (.lab m)} (ok : Separated r s)
    (he : Admits exec True r) (γ : I.env Γ) (x : I.lab m) :
    Projects (kinds exec) (Tree.forget (r.den γ x))
      (Tree.forget ((erase r s ok).den (I.renEnv s.embed γ) x)) :=
  uniform_projects (term_uniform (erase_spec r s ok) he _ x) γ rfl

/-- The result contains no ghost former even when the input uses
specification actions. The two attributes are independent. -/
theorem erase_real (r : CTm T Γ l P) (s : Scope Γ Δ) (ok : Separated r s) :
    Admits (fun _ => True) False (erase r s ok) :=
  (erase_exec _ _ _ ok).mpr (separated_current ok)

theorem erasedTree_eq {r : CTm T Γ l .reg} (ok : Separated r s)
    {γ γ' : I.env Γ} (eq : I.renEnv s.embed γ = I.renEnv s.embed γ') :
    erasedTree r s ok γ = erasedTree r s ok γ' :=
  congrArg (fun δ => Tree.forget ((erase r s ok).den δ)) eq

end SSA.ExecGhost
