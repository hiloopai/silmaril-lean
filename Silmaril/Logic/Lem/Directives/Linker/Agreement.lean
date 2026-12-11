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

/-- Positive evidence for two symbols at the same scheme. An opaque
component can decline comparison even when the symbols are identical. -/
abbrev SymbolEq (F : Fragment) := F.SymbolEq

/-- Compare the original scheme, identity and every type argument.
A phantom parameter can affect the meaning even when the result type agrees. -/
def sameRef (cmp : SymbolEq F) : (t u : Ref F n) → Option (PLift (t = u))
  | ⟨s, x, args⟩, ⟨r, y, more⟩ =>
    if h : s = r then do
      let ⟨id⟩ ← cmp r (h ▸ x) y
      if eq : ∀ i, (h ▸ args : Fin r.arity → Ty n) i = more i then
        return ⟨by cases h; cases id; cases funext eq; rfl⟩
      else none
    else none

/-- Compare syntax under binders, using the supplied symbol evidence. -/
def sameSyntaxWith (cmp : SymbolEq F) {d : Nat} : (t u : Linked F n d) → Option (PLift (t = u))
  | .global t, .global u => (sameRef cmp t u).map fun e => ⟨by rw [e.down]⟩
  | .var i, .var j => if h : i = j then some ⟨by rw [h]⟩ else none
  | .bool x, .bool y => if h : x = y then some ⟨by rw [h]⟩ else none
  | .lam a t, .lam b u => do
    if h : a = b then
      let ⟨e⟩ ← sameSyntaxWith cmp t u
      return ⟨by rw [h, e]⟩
    else none
  | .app t x, .app u y => do
    let ⟨f⟩ ← sameSyntaxWith cmp t u
    let ⟨g⟩ ← sameSyntaxWith cmp x y
    return ⟨by rw [f, g]⟩
  | _, _ => none

/-- Compare without an interpretation of symbol identity. -/
def sameSyntax (t u : Linked F n d) : Option (PLift (t = u)) :=
  sameSyntaxWith (fun _ _ _ => none) t u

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
def compareBodiesWith (cmp : SymbolEq F) {s : Scheme} (t u : Body F s) :
    Option (PLift (∀ (D : TypeModel) (M : @Model D F), t.value M = u.value M)) := do
  let ⟨eq⟩ ← sameSyntaxWith cmp (beta t).erase (beta u).erase
  return ⟨fun _ M => (beta_value M t).symm.trans
    ((congrArg (fun v : Body F s => v.value M) (Term.erase_injective eq)).trans (beta_value M u))⟩

/-- Compare two bodies without supplying any global identifications. -/
def compareBodies {s : Scheme} (t u : Body F s) :
    Option (PLift (∀ (D : TypeModel) (M : @Model D F), t.value M = u.value M)) :=
  compareBodiesWith (fun _ _ _ => none) t u

theorem eta_value (M : Model F) {s : Scheme} (t : Body F s) :
    (Inline.eta t).value M = t.value M :=
  funext fun δ => Inline.eval_eta M δ t _

/-- A target representation can omit trailing formals. Compare the
two bodies at their full curried arity, including all global instances. -/
def compareFunctionsWith (cmp : SymbolEq F) {s : Scheme} (t u : Body F s) :
    Option (PLift (∀ (D : TypeModel) (M : @Model D F), t.value M = u.value M)) :=
  (compareBodiesWith cmp (s := s) (Inline.eta t) (Inline.eta u)).map fun eq =>
    ⟨fun D M => (eta_value M t).symm.trans ((eq.down D M).trans (eta_value M u))⟩

end Silmaril.Logic.Lem.Directives.Linker
