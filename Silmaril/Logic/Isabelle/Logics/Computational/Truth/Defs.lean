module

public import Silmaril.Logic.Isabelle.Logics.CCL.Thms
public import Silmaril.Logic.Isabelle.Logics.LCF.Thms

/-! # A shared recursive truth fragment of CCL and LCF -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.Computational

/-- Truth expressions with scoped recursion. `here` names the nearest
recursive binder and `up` weakens an expression across a binder. -/
inductive Truth : ℕ → Type where
  | bottom {k} : Truth k
  | bit {k} (b : Bool) : Truth k
  | here {k} : Truth (k + 1)
  | up {k} (e : Truth k) : Truth (k + 1)
  | cond {k} (b x y : Truth k) : Truth k
  | fix {k} (body : Truth (k + 1)) : Truth k

namespace Truth

def Env : ℕ → Type
  | 0 => Unit
  | k + 1 => Env k × Option Bool

/-- Each recursive computation starts at bottom. On flat Booleans one
iteration suffices. The adequacy theorems justify this executable test. -/
def value : {k : ℕ} → Truth k → Env k → Option Bool
  | _, .bottom, _ => none
  | _, .bit b, _ => some b
  | _, .here, ρ => ρ.2
  | _, .up e, ρ => e.value ρ.1
  | _, .cond b x y, ρ => (b.value ρ).bind fun t => if t then x.value ρ else y.value ρ
  | _, .fix e, ρ => e.value (ρ, none)

def literal : Option Bool → CCL.Term
  | none => .bot
  | some b => .bit b

def capture : {k : ℕ} → Env k → CCL.Term
  | 0, _ => .tt
  | _ + 1, ρ => .pair (capture ρ.1) (literal ρ.2)

def extendBody (b : CCL.Body) := CCL.Body.subst b (.pair .env .x) (.bit true) (.bit true)

/-- A binder stores the old environment and the recursive call in a lazy pair. -/
def body : {k : ℕ} → Truth k → CCL.Body
  | _, .bottom => .bot
  | _, .bit b => .bit b
  | _, .here => .cases .env .bot .bot .y .bot (.bit true)
  | _, .up e => .cases .env .bot .bot (.subst e.body .x (.bit true) (.bit true)) .bot (.bit true)
  | _, .cond b x y => .cases b.body x.body y.body .bot .bot (.bit true)
  | _, .fix e =>
    let d := CCL.Body.lam (.subst (extendBody e.body) .env (.app .x .x) (.app .x .x)) .env
    .app d d

def program {k} (e : Truth k) (ρ : Env k) : CCL.Term := e.body.call (capture ρ) .tt

def scope : ℕ → LCF.Ty
  | 0 => .void
  | k + 1 => .prod (scope k) .tr

def term : {k : ℕ} → Truth k → LCF.Tm (scope k) .tr
  | _, .bottom => .uu
  | _, .bit b => .bit b
  | _, .here => .arg
  | _, .up e => e.term.up
  | _, .cond b x y => .cond b.term x.term y.term
  | _, .fix e => .fix (.lam e.term)

def flat : Option Bool → Part Bool
  | none => Part.none
  | some b => Part.some b

noncomputable def environment (M : LCF.Model) : {k : ℕ} → Env k → M.D (scope k)
  | 0, _ => ⊥
  | _ + 1, ρ => (environment M ρ.1, flat ρ.2)

end Truth
end Silmaril.Logic.Isabelle.Logics.Computational
