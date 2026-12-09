module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

/-- A new lifetime extends the local context. All caller data and the
executable body are weakened through the fresh sort slot. -/
def LayoutBodyJudgment.newLifetimeTail (body : LayoutBodyJudgment Γ) (parents : List (LftTerm Γ)) :
    LayoutBodyJudgment (.lft :: Γ) :=
  let tail := body.subst Substitution.weakenLft
  { tail with localLifetimes :=
    (.var .here, parents.map (Atom.replace Substitution.weakenLft)) :: tail.localLifetimes }

def LayoutBodyJudgment.endLifetime (body : LayoutBodyJudgment Γ) (κ : LftTerm Γ)
    (parents : List (LftTerm Γ)) (input : LayoutResources Γ) : LayoutBodyJudgment Γ :=
  { body with localLifetimes := (κ, parents) :: body.localLifetimes,
              input := input, code := .endLifetime body.code }

/-- Ordered recovery at the matching lifetime. An unchanged entry can be
framed through the update, including a block on a different lifetime. -/
inductive UnblockLayout (κ : LftTerm Γ) : LayoutResources Γ → LayoutResources Γ → Prop where
  | nil : UnblockLayout κ [] []
  | recover (path : LayoutPath Γ) (ty : LayoutType Γ) {T U : LayoutResources Γ}
      (tail : UnblockLayout κ T U) :
      UnblockLayout κ (.blockedLayout path κ ty :: T) (.hastyLayout path ty :: U)
  | recoverPlain (path : Path Γ) (ty : Ty Γ) {T U : LayoutResources Γ}
      (tail : UnblockLayout κ T U) :
      UnblockLayout κ (.plain (.blocked path κ ty) :: T) (.plain (.hasty path ty) :: U)
  | keep (entry : LayoutResource Γ) {T U : LayoutResources Γ} (tail : UnblockLayout κ T U) :
      UnblockLayout κ (entry :: T) (entry :: U)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
