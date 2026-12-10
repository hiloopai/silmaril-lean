module

public import Silmaril.Logic.Lem.Directives.Linker.Expression
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Expansion

/-! # Certificates for instances and for beta-equivalent replacement bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration

variable {F : Fragment} {T : TypeModel} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem eval_insertBody (M : Model F) (r : Ref F n) (b : Body F r.scheme)
    (hb : b.value M = M r.scheme r.sym) (δ : TyEnv n) (ρ : Env δ Γ) :
    (insertBody r b).eval M δ ρ = r.eval M δ :=
  Proofs.eval_insertBody M r b hb δ ρ

/-- Syntactic comparison with positive evidence. Fragment identities are
opaque. The default comparison refuses globals, even with matching names. -/
def sameSyntax {d : Nat} : (t u : Linked F n d) → Option (PLift (t = u))
  | .var i, .var j => if h : i = j then some ⟨by rw [h]⟩ else none
  | .bool x, .bool y => if h : x = y then some ⟨by rw [h]⟩ else none
  | .lam a t, .lam b u => do
    if h : a = b then
      let ⟨e⟩ ← sameSyntax t u
      return ⟨by rw [h, e]⟩
    else none
  | .app t x, .app u y => do
    let ⟨f⟩ ← sameSyntax t u
    let ⟨g⟩ ← sameSyntax x y
    return ⟨by rw [f, g]⟩
  | _, _ => none

/-- One pass of head beta contraction without replacing globals. -/
def beta (t : Term F Γ a) : Term F Γ a := Inline.expand (fun r => .global r) t

theorem eval_beta (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ) (t : Term F Γ a) :
    (beta t).eval M δ ρ = t.eval M δ ρ :=
  Inline.eval_expand M δ (rep := fun r => .global r) (fun _ _ => rfl) t ρ

theorem beta_value (M : Model F) {s : Scheme} (t : Body F s) :
    (beta t).value M = t.value M :=
  funext fun δ => eval_beta M δ _ t

/-- Successful comparison proves equality for every interpretation. Failure
is inconclusive. No comparison of values at finitely many types is used. -/
def compareBodies {s : Scheme} (t u : Body F s) :
    Option (PLift (∀ (D : TypeModel) (M : @Model D F), t.value M = u.value M)) := do
  let ⟨eq⟩ ← sameSyntax (beta t).erase (beta u).erase
  return ⟨fun _ M => (beta_value M t).symm.trans
    ((congrArg (fun v : Body F s => v.value M) (Term.erase_injective eq)).trans (beta_value M u))⟩

end Silmaril.Logic.Lem.Directives.Linker
