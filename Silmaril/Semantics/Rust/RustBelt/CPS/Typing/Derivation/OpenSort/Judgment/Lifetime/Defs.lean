module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

/-- The lifetime binder scopes over the logical tail. The executable tail
is weakened from the caller because the lifetime binder erases. -/
def BodyJudgment.newLifetimeTail (body : BodyJudgment Γ) (parents : List (LftTerm Γ)) :
    BodyJudgment (.lft :: Γ) :=
  let tail := body.subst Substitution.weakenLft
  { tail with localLifetimes :=
      (.var .here, parents.map (Atom.replace Substitution.weakenLft)) :: tail.localLifetimes }

/-- The ended lifetime is still in scope as a sort variable. Only its local
entry is consumed. The incoming resources are the pre-unblock context. -/
def BodyJudgment.endLifetime (body : BodyJudgment Γ) (κ : LftTerm Γ)
    (parents : List (LftTerm Γ)) (input : Resources Γ) : BodyJudgment Γ :=
  { body with localLifetimes := (κ, parents) :: body.localLifetimes,
              input := input, code := .endLifetime body.code }

/-- Ordered recovery at a syntactically matching lifetime. Framed entries are
preserved in place, including entries blocked on unrelated lifetimes. -/
inductive UnblockResources (κ : LftTerm Γ) : Resources Γ → Resources Γ → Prop where
  | nil : UnblockResources κ [] []
  | recover (path : Path Γ) (ty : Ty Γ) {T U : Resources Γ}
      (tail : UnblockResources κ T U) :
      UnblockResources κ (.blocked path κ ty :: T) (.hasty path ty :: U)
  | keep (entry : Resource Γ) {T U : Resources Γ} (tail : UnblockResources κ T U) :
      UnblockResources κ (entry :: T) (entry :: U)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
