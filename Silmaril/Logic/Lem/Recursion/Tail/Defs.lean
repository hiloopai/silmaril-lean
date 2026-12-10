module

public import Silmaril.Logic.Lem.Recursion.Lowering.Defs

/-! # Tail-only recursion and total completions -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d}

/-- Each selected path returns an old value or forwards one call unchanged. -/
inductive Body.IsTail : {b : Ty n} → Body F S Γ b → Prop where
  | ret {b : Ty n} (t : Term F Γ b) : IsTail (.ret t)
  | branch {b : Ty n} (p : Term F Γ .bool) {yes no : Body F S Γ b}
      (hy : IsTail yes) (hn : IsTail no) : IsTail (.branch p yes no)
  | tail (i : Fin k) (arg : Term F Γ (S.dom i)) : IsTail (.tail i arg)

def Group.IsTail (g : Group F S) : Prop :=
  ∀ i, ∀ c ∈ (g.rules i).clauses, c.body.IsTail

/-- Share the same fallback at all calls of each result type. -/
def Signature.uniform (S : Signature n k) {δ : TyEnv n} (v : ∀ b, Val δ b) : Table S δ Id :=
  fun x => v (S.cod x.1)

noncomputable def Group.extendPartial (g : Group F S) (M : Model F)
    (v : ∀ (δ : TyEnv n) b, Val δ b) : Model (F.sum S.fragment) :=
  M.sum (S.model fun δ => g.complete M δ (S.uniform (v δ)))

end Silmaril.Logic.Lem.Recursion
