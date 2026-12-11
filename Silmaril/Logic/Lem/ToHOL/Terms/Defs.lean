module

public import Silmaril.Logic.Lem.ToHOL.Representation.Defs

/-! # Relating linked Lem expressions to locally nameless HOL syntax -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {Δ : List HOLLight.Ty} {a : Ty n}

/-- The original context uses distinct free names. New binders are de Bruijn indices. -/
def var (xs : List (Ty n)) (depth i : Nat) (a : Ty n) : HOLLight.Tm :=
  if i < depth then .bvar i else .fvar (i - depth) (ty xs a)

def literal : Bool → HOLLight.Tm
  | true => .truth
  | false => .falsity

/-- Structural validation independent of slot allocation. A shared table
may use the same constant for repeated occurrences of a resolved instance. -/
inductive Represents (b : Binding F l) :
    Nat → {d : Nat} → {Γ : Ctx n d} → {a : Ty n} → Term F Γ a → HOLLight.Tm → Prop where
  | var {k d Γ} (i : Fin d) :
      Represents b k (.var (Γ := Γ) i) (var l.types k i.val (Γ i))
  | global {k d} {Γ : Ctx n d} {r j} (h : b.refs[j]? = some r) :
      Represents b k (.global (Γ := Γ) r) (.const (.user j []))
  | bool {k d} {Γ : Ctx n d} (v) : Represents b k (.bool (Γ := Γ) v) (literal v)
  | lam {k d} {Γ : Ctx n d} {a c} {t : Term F (Γ.push a) c} {u}
      (h : Covers l.types a) (body : Represents b (k + 1) t u) :
      Represents b k (.lam t) (.lam (ty l.types a) u)
  | app {k d} {Γ : Ctx n d} {a c} {f : Term F Γ (.arr a c)} {x : Term F Γ a} {u v}
      (fn : Represents b k f u) (arg : Represents b k x v) :
      Represents b k (.app f x) (.app u v)

/-- The target bound context records the lambda domains already traversed. -/
structure Fits (xs : List (Ty n)) (Γ : Ctx n d) (Δ : List HOLLight.Ty) : Prop where
  covers : ∀ i, Covers xs (Γ i)
  lookup : ∀ i : Fin d, i.val < Δ.length → Δ[i.val]? = some (ty xs (Γ i))

theorem Fits.empty {xs : List (Ty n)} (h : ∀ i, Covers xs (Γ i)) : Fits xs Γ [] :=
  ⟨h, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem Fits.push {xs : List (Ty n)} (h : Fits xs Γ Δ) (ha : Covers xs a) :
    Fits xs (Γ.push a) (ty xs a :: Δ) :=
  ⟨Fin.cases ha h.covers,
    Fin.cases (fun _ => rfl) (fun i hi => h.lookup i (Nat.lt_of_succ_lt_succ hi))⟩

variable {tm : TypeModel}

universe w

/-- Read arbitrary HOL environments back through the supplied equivalences. -/
def Representation.pull {b : Binding F l} {M : Model F} {δ : TyEnv n} {N : HOLLight.Model.{w} l.sig}
    (R : Representation b M δ N) (ρ : HOLLight.TypeValuation.{w}) (h : Fits l.types Γ Δ)
    (ν : HOLLight.FreeEnv N ρ) (η : HOLLight.BoundEnv N ρ Δ) : Env δ Γ :=
  fun i => (R.encode ρ (h.covers i)).symm
    (if hi : i.val < Δ.length then η i.val _ (h.lookup i hi)
     else ν (i.val - Δ.length) (ty l.types (Γ i)))

/-- The pullback in the canonical induced model. -/
def pull (b : Binding F l) (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})
    (h : Fits l.types Γ Δ) (ν : HOLLight.FreeEnv (b.model M δ) ρ)
    (η : HOLLight.BoundEnv (b.model M δ) ρ Δ) : Env δ Γ :=
  (b.representation M δ).pull ρ h ν η

end Silmaril.Logic.Lem.ToHOL
