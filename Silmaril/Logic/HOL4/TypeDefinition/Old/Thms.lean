module

public import Silmaril.Logic.HOL4.TypeDefinition.Old.Defs
import Silmaril.Proofs.Logic.HOL4.TypeDefinition.Old

@[expose] public section

namespace Silmaril.Logic.HOL4

variable {O : TypeOps} {q : QName} {S : Signature O} {M N : Model S}
variable {H J : Families O} {A : Ty O 0} {Γ : List (Ty O 0)}

theorem Term.avoids_type (t : Term S Γ A) (safe : t.avoids q) : A.avoids q :=
  Proofs.Logic.HOL4.avoids_type t safe

theorem Families.AgreeOutside.value_eq (h : H.AgreeOutside q J) (A : Ty O 0) (safe : A.avoids q) :
    Value H A = Value J A :=
  Proofs.Logic.HOL4.value_eq h A safe

/-- Transport old instances. The old language places no constraints
on instances that use the newly introduced type. -/
noncomputable def Model.reassign (M : Model S) (J : Families O) (h : M.families.AgreeOutside q J) :
    Model S where
  families := J
  value r s e σ := if safe : (s.type.subst σ).avoids q then
    cast (h.value_eq _ safe) (M.value r s e σ)
    else @HOL.defaultValue _ J.toHOL (s.type.subst σ).lower

theorem Model.reassign_agrees (M : Model S) (J : Families O) (h : M.families.AgreeOutside q J) :
    M.AgreeOutside q (M.reassign J h) := by
  refine ⟨h, fun c e safe => ?_⟩
  unfold Instance.type at safe
  simp [reassign, safe]

theorem Model.AgreeOutside.denote (h : M.AgreeOutside q N) (t : Term S Γ A) (safe : t.avoids q)
    (ρ : Env M.families Γ) (η : Env N.families Γ)
    (vars : ∀ a (i : Var Γ a), HEq ((Term.var i).denote M ρ) ((Term.var i).denote N η)) :
    HEq (t.denote M ρ) (t.denote N η) :=
  Proofs.Logic.HOL4.denote_old h t safe ρ η vars

theorem Model.AgreeOutside.closed (h : M.AgreeOutside q N) (t : Term S [] A) (safe : t.avoids q) :
    HEq (t.closed M) (t.closed N) :=
  h.denote t safe _ _ (fun _ i => nomatch i)

end Silmaril.Logic.HOL4
